import GraphAlgorithms.ExactFactor
import MatrixAlgorithms.Banked.Dense
import GraphAlgorithms.Banked.SparseSolve

/-! A reference factor builder. Scan the current pivot column and append
one edit per strictly negative entry. The diagonal and all zeros are skipped. -/
namespace RealRAM.Schur.RAM
noncomputable section
open GraphAlgorithms.Schur
open MatrixAlgorithms.SparseFactor
variable {n m p : ℕ} {s t : Memory} {A : Mat n} {ops : List (Edit n)}
  {G : Graph n m} {d b : Vec n}

structure Table (ops : List (Edit n)) (s : Memory) : Prop where
  count : s.nat 0 3 = ops.length
  dst : ∀ i (hi : i < ops.length), s.nat 3 i = ops[i].dst.val
  src : ∀ i (hi : i < ops.length), s.nat 4 i = ops[i].src.val
  weight : ∀ i (hi : i < ops.length), s.scalar 3 i = ops[i].weight

theorem Table.keep {a : BankId} (h : Table ops s) (f : ScalarFrame a s t) (ha : 3 ≠ a) :
    Table ops t :=
  ⟨by rw [f.nat,h.count], fun i hi => by rw [f.nat,h.dst i hi],
    fun i hi => by rw [f.nat,h.src i hi],fun i hi => by rw [f.scalar 3 ha,h.weight i hi]⟩

structure Data (G : Graph n m) (d b : Vec n) (p : ℕ) (A : Mat n)
    (ops : List (Edit n)) (s : Memory) : Prop where
  input : Input G d b s
  precision : s.nat 0 2 = p
  mat : Holds 1 (Dense.flat A) s
  table : Table ops s

def append (s : Memory) (q : ℕ) (e : Edit n) :=
  (((s.write 3 q e.weight).writeNat 3 q e.dst).writeNat 4 q e.src).writeNat 0 3 (q+1)

theorem Table.append_edit (h : Table ops s) (e : Edit n) :
    Table (ops ++ [e]) (append s ops.length e) := by
  constructor
  · simp [append,Memory.writeNat]
  all_goals
    intro i hi
    by_cases lt : i < ops.length
    · simp only [List.getElem_append_left lt]
      simp [append,Memory.writeNat,Memory.write,lt.ne,
        h.dst i lt,h.src i lt,h.weight i lt]
    · simp only [List.length_append,List.length_singleton] at hi
      have : i = ops.length := by omega
      subst i
      simp [append,Memory.writeNat,Memory.write]

theorem Data.append_edit (h : Data G d b p A ops s) (e : Edit n) :
    Data G d b p A (ops ++ [e]) (append s ops.length e) := by
  have g := h.input.graph
  refine ⟨⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩,?_,?_,h.table.append_edit e⟩
  · exact g.vertices
  · exact g.edges
  · exact g.src
  · exact g.dst
  · exact g.weight
  · exact h.input.diag
  · exact h.input.rhs
  · exact h.precision
  · exact h.mat

def pivot : NatExpr 2 true := NatExpr.index 1
def entry {depth : ℕ} (i j : NatExpr depth true) := ScalarExpr.load 1 (Dense.offset (header 0) i j)

def push :=
  Code.store 3 (header 3) (.sub .zero (.div (entry idx pivot) (entry pivot pivot))) ;;
  .storeNat 3 (header 3) idx ;;
  .storeNat 4 (header 3) pivot ;;
  .storeNat 0 (.lit 3) (.add (header 3) (.lit 1))

def emit := Code.branch (.below (entry idx pivot) .zero) push .skip

theorem emit_spec (h : Network A) (k i : Fin n) :
    Hoare emit (Data G d b p A ops)
      (Data G d b p A (ops ++ (record A k i).toList)) 44 (RealRAM.push i.val (RealRAM.push k.val emptyEnv)) := by
  intro s hs
  have read (i j : Fin n) : s.scalar 1 (j.val + s.nat 0 0 * i.val) = A i j := by
    rw [hs.input.graph.vertices]
    exact Dense.cell hs.mat i j
  have test : (Test.below (entry idx pivot) .zero).read (RealRAM.push i.val (RealRAM.push k.val emptyEnv)) s = decide (A i k < 0) :=
    congrArg (fun v : ℝ => decide (v < 0)) (read i k)
  simp only [emit,Code.run, Test.eval, Usage.append,test]
  by_cases lt : A i k < 0
  · have ne : i ≠ k := by rintro rfl; exact (h.diag _).not_gt lt
    let e : Edit n := ⟨i,k,coeff A k i,ne⟩
    have r : record A k i = some e := by simp [record,ne,lt.ne,e]
    rw [ite_eq_left (decide_eq_true lt),r]
    refine ⟨?_,le_rfl⟩
    change Data G d b p A (ops ++ [e]) (push.run (RealRAM.push i.val (RealRAM.push k.val emptyEnv)) s).value
    have run : (push.run (RealRAM.push i.val (RealRAM.push k.val emptyEnv)) s).value = append s ops.length e := by
      have one : RealRAM.push i.val (RealRAM.push k.val emptyEnv) 1 = k.val := rfl
      have zero : RealRAM.push i.val (RealRAM.push k.val emptyEnv) 0 = i.val := rfl
      simp [push, Code.run, NatExpr.eval, ScalarExpr.eval, one, zero,
        entry, Dense.offset, header, idx, pivot, NatExpr.read, ScalarExpr.read,
        Memory.writeNat, Memory.write, read, hs.table.count, append, e, coeff, ne]
    rw [run]
    exact hs.append_edit e
  have r : record A k i = none := by
    by_cases a : i = k
    · simp [record,a]
    have z := le_antisymm (h.off i k a) (not_lt.mp lt)
    simp [record,a,z]
  rw [ite_eq_right (by simpa using lt : ¬ decide (A i k < 0) = true), r]
  exact ⟨by simpa using hs,by change 10 ≤ 44; decide⟩

def column := Code.forRange (header 0) emit

theorem column_spec (h : Network A) (k : Fin n) :
    Hoare column (Data G d b p A ops) (Data G d b p A (ops ++ edits A k))
      (3 + n*46) (RealRAM.push k.val emptyEnv) := by
  let I := fun r => Data G d b p A (ops ++ ((List.finRange n).take r).filterMap (record A k))
  suffices t : Hoare column (Data G d b p A ops) (I n) (3+n*46) (RealRAM.push k.val emptyEnv) by
    simpa only [I,edits,List.take_of_length_le (List.length_finRange (n := n)).le] using t
  apply Hoare.loop_const (header 0) n I 44
  · intro s hs
    exact ⟨hs.input.graph.vertices,by simpa [I] using hs⟩
  intro i hi
  have hl : i < (List.finRange n).length := by simpa using hi
  have one (j : Fin n) : [j].filterMap (record A k) = (record A k j).toList := by
    rw [List.filterMap_cons]
    cases record A k j <;> rfl
  simp only [I,List.take_succ_eq_append_getElem hl,List.filterMap_append,← List.append_assoc,one]
  rw [List.getElem_finRange]
  exact emit_spec h k (⟨i,hi⟩ : Fin n)

end
end RealRAM.Schur.RAM

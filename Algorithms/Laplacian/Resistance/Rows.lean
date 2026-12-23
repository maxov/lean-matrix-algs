import Algorithms.Laplacian.Resistance.Demand
import Algorithms.Matrix.RowMajor.Array

/-! A scan over a row-major tape of sign bits, with one vertex demand
per row. The caller can use the output in place as a flat dense matrix. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m r w p q : ℕ} {G : Graph n m} {ε : ℝ} {s : D} {σ : Fin r → Fin m → Bool}

def demands (G : Graph n m) (ε : ℝ) (σ : Fin r → Fin m → Bool) : Dense.Mat r n :=
  Matrix.of fun i => signed G.inUnits (coefficients G ε) (σ i)

private def advance : Block :=
  .seq (.op (.alu .wordAdd 20 ![20,19])) <| .seq (.op (.alu .wordAdd 21 ![21,18])) <|
  .seq (.op (.const 3 (.word 1))) (.op (.alu .wordAdd 17 ![17,3]))

def demandRows : Block := .loop (belowLength 17 22) (.seq makeDemand advance)

structure Cursor (n m r q p i : ℕ) (s : D) : Prop where
  zero : s.regs 0 = .inl 0
  index : s.regs 17 = .inl i
  vertices : s.regs 18 = .inl n
  edges : s.regs 19 = .inl m
  row : s.regs 20 = .inl (q+i*m)
  dest : s.regs 21 = .inl (p+i*n)
  count : s.regs 22 = .inl r

private theorem advance_spec {i : ℕ} (h : Cursor n m r q p i s)
    (wi : i+1 < 2^w) (wq : q+(i+1)*m < 2^w) (wp : p+(i+1)*n < 2^w) :
    ∃ t, Exec w advance s t 4 ∧ Cursor n m r q p (i+1) t ∧ t.mem = s.mem := by
  rw [Nat.succ_mul,← Nat.add_assoc] at wp wq
  refine ⟨_,thenDo 3 (exec_wordAdd h.row h.edges wq) <|
    thenDo 2 (exec_wordAdd (u := p+i*n) (v := n) (by exact h.dest) (by exact h.vertices) wp) <|
    thenDo 1 (exec_word (by omega : 1 < 2^w))
      (exec_wordAdd (u := i) (v := 1) (by exact h.index) rfl wi),
    ⟨h.zero,rfl,h.vertices,h.edges,?_,?_,h.count⟩,rfl⟩
  all_goals rw [Nat.succ_mul,← Nat.add_assoc]; rfl

private structure Done (G : Graph n m) (ε : ℝ) (σ : Fin r → Fin m → Bool)
    (q p i : ℕ) (s : D) : Prop extends Cursor n m r q p i s where
  input : OutputsSlice s.mem 0 (preparedEnc.encode (prepared G ε))
  unread : ∀ j : Fin r, i ≤ j.val → BitRow s (q+j.val*m) (σ j)
  output : ∀ j : Fin r, j.val < i → Holds s (p+j.val*n) (demands G ε σ j)

private theorem step {i : ℕ} (h : Done G ε σ q p i s)
    (idx : i < r) (len : r < 2^w) (gap : COO.width m+2+m ≤ q)
    (sep : q+r*m ≤ p) (room : p+r*n < 2^w) :
    ∃ t, ExecWithin w (.seq makeDemand advance) s t (4*n+36*m+34) ∧
      WritesIn w (.seq makeDemand advance) s (Set.Ico q (q+r*m) ∪ Set.Ico p (p+r*n)) ∧
      Done G ε σ q p (i+1) t := by
  have rows := Nat.mul_le_mul_right m idx
  have dest := Nat.mul_le_mul_right n idx
  rw [Nat.succ_mul] at rows dest
  obtain ⟨d,run,out,writes,z,a,b⟩ := makeDemand_spec h.zero h.row h.dest h.input
    (h.unread ⟨i,idx⟩ le_rfl) (by omega) (by omega) (by omega : p+i*n+n < 2^w)
  have cur : Cursor n m r q p i d := ⟨z,(Frame.saved run 17 (by decide)).trans h.index,
    (Frame.saved run 18 (by decide)).trans h.vertices,(Frame.saved run 19 (by decide)).trans h.edges,
    a,b,(Frame.saved run 22 (by decide)).trans h.count⟩
  obtain ⟨t,next,last,mem⟩ := advance_spec cur (by omega : i+1 < 2^w)
    (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega)
  have frame := (WritesIn.frame writes run).2
  refine ⟨_,run.seq next.within,AtOps.seq run (WritesIn.mono writes ?_) (WritesIn.read (by decide)),
    ⟨last,?_,?_,?_⟩⟩
  · intro j hj
    simp only [Set.mem_union,Set.mem_Ico] at hj ⊢
    omega
  · apply Record.keepSlice h.input
    intro j _ hj
    rw [prepared_length] at hj
    exact (congrFun mem _).trans (frame j (by simp only [Set.mem_union,Set.mem_Ico]; omega))
  · intro j hj e
    have low := Nat.mul_le_mul_right m hj
    have high := Nat.mul_le_mul_right m j.isLt
    rw [Nat.succ_mul] at low high
    exact (congrFun mem _).trans ((frame _ (by simp only [Set.mem_union,Set.mem_Ico]; omega)).trans
      (h.unread j (by omega) e))
  intro j hj u
  by_cases eq : j = ⟨i,idx⟩
  · subst j
    exact (congrFun mem _).trans (out u)
  have earlier : j.val < i := by
    have : j.val ≠ i := fun e => eq (Fin.ext e)
    omega
  have high := Nat.mul_le_mul_right n earlier
  rw [Nat.succ_mul] at high
  exact (congrFun mem _).trans ((frame _ (by simp only [Set.mem_union,Set.mem_Ico]; omega)).trans
    (h.output j earlier u))

theorem demandRows_spec (cur : Cursor n m r q p 0 s)
    (data : OutputsSlice s.mem 0 (preparedEnc.encode (prepared G ε)))
    (tape : ∀ i : Fin r, BitRow s (q+i.val*m) (σ i))
    (len : r < 2^w) (gap : COO.width m+2+m ≤ q)
    (sep : q+r*m ≤ p) (room : p+r*n < 2^w) :
    ∃ t, ExecWithin w demandRows s t (r*(4*n+36*m+36)+2) ∧
      WritesIn w demandRows s (Set.Ico q (q+r*m) ∪ Set.Ico p (p+r*n)) ∧
      ArrayAt t w p (Dense.flat (demands G ε σ)) ∧ Cursor n m r q p r t ∧
      OutputsSlice t.mem 0 (preparedEnc.encode (prepared G ε)) := by
  have start : Done G ε σ q p 0 s := ⟨cur,data,fun i _ => tape i,fun _ hi => by omega⟩
  obtain ⟨t,run,writes,h⟩ := scanWithWrites 17 22 len (Done G ε σ q p)
    (fun _ _ h => ⟨h.index,h.count⟩) start (fun _ _ h idx => step h idx len gap sep room)
  exact ⟨_,run,writes,Dense.flat_of_rows room (fun i => h.output i i.isLt),h.toCursor,h.input⟩

end GraphAlgorithms.Graph.Resistance

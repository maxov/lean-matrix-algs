import Algorithms.Cut.Uniform.LocalSearch.Theory.Minimum
import Algorithms.Cut.Uniform.LocalSearch.PassWork
import Algorithms.Machine.RAM.Recursion

/-! Run passes to a local minimum. The next pass starts on the previous
pass's final state. Its initial score is already available. -/
namespace UniformCut.RAM.Improve.Search
open GraphAlgorithms Cut MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
variable {n m w : ℕ} {s : D} (G : GraphAlgorithms.Graph n m)

def advance : Block :=
  .seq (.op (.copy 14 12)) (.seq (.op (.const 13 (.word 0))) visit)
def repeatPass : Block := .loop (.test .lt ![12,14]) advance
def program : Block := .seq evaluate <| .seq commit <| .seq advance <| .seq repeatPass
  (.op (.alu .wordSub 13 ![6,3]))

def price (n m : ℕ) := n*(17*m+6*n+44)+4
def budget (S : Finset (Fin n)) :=
  17*m+6*n+30 + price n m + (search G).total (fun _ => price n m + 2) S

abbrev WriteSet (n m : ℕ) := Frame (M := real) (r := 24) Set.univ (changes n m)

def scored : Rep real 24 (Finset (Fin n)) := fun w S s =>
  6 ≤ w ∧ m*3+2+n < 2^w ∧ Ready G S s ∧ s.regs 12 = .inr (sparsity G S)

def afterPass : Rep real 24 (Finset (Fin n)) := fun w S s =>
  scored G w (pass G S) s ∧ s.regs 14 = .inr (sparsity G S)

theorem advance_spec :
    Realizes advance (scored G) (afterPass G) id (fun _ => price n m) (WriteSet n m) := by
  rintro w S s ⟨wide,fit,h,v⟩
  have save : Exec (M := real) w (.op (.copy 14 12)) s (s.set 14 (.inr (sparsity G S))) 1 := by
    apply Cslib.Program.Exec.op
    change (Op.copy (M := real) 14 12).eval w s = _
    simp [Op.eval,real,model,admissible,Data.move,v]
  have init := exec_word (s := s.set 14 (.inr (sparsity G S))) (dst := 13) (Nat.two_pow_pos w)
  obtain ⟨t,loop,⟨_,_,last⟩,g⟩ := visit_spec G w S ((s.set 14 (.inr (sparsity G S))).set 13 (.inl 0))
    ⟨wide,fit,⟨⟨h.stored,h.len,h.one,h.base⟩,v,rfl⟩⟩
  exact ⟨_,(save.within.seq (init.within.seq loop)).mono (by dsimp only [price]; omega),
    ⟨⟨wide,fit,last.toReady,last.score⟩,g.reg 14 (by simp)⟩,⟨by simp,g.mem⟩⟩

theorem repeat_spec :
    Realizes repeatPass (afterPass G) (afterPass G) (result G)
      (fun S => (search G).total (fun _ => price n m + 2) S + 2) (WriteSet n m) := by
  refine Realizes.tailRec (cost := fun _ => price n m) (search G) ?_ ?_
  · intro w S s h
    exact lt_eval w h.1.2.2.2 h.2
  intro w S s h
  exact advance_spec G w (pass G S) s h.1.1

theorem call (S : Finset (Fin n)) (h : stored G w S s) :
    ∃ t, ExecWithin w program s t (budget G S) ∧ stored G w (result G S) t ∧
      slice 13 vectorEnc w (List.ofFn (indicator (result G S))) t ∧ WriteSet n m s t := by
  obtain ⟨wide,fit,mem⟩ := h
  obtain ⟨d,score,ready,v,_,_,f⟩ := evaluate_spec wide fit.le mem
  have save := commit_spec (w := w) v
  obtain ⟨e,start,firstPass,g⟩ := advance_spec G w S (d.set 12 (.inr (sparsity G S)))
    ⟨wide,fit,⟨ready.stored,ready.len,ready.one,ready.base⟩,rfl⟩
  obtain ⟨t,passes,⟨last,_⟩,fr⟩ := repeat_spec G w S e firstPass
  rw [fixed] at last
  have r := last.2.2.1
  have ret := exec_wordSub (w := w) (dst := 13) r.base r.one (by omega) (by omega)
  have data := (MatrixAlgorithms.split (l := edges G) (r := SideData (result G S)) r.stored).2
  rw [edge_length,zero_add] at data
  refine ⟨_,(score.seq (save.within.seq (start.seq (passes.seq ret.within)))).mono
    (by dsimp only [budget]; omega),⟨wide,fit,r.stored⟩,?_,
    ⟨by simp,fun j hj => (fr.mem j hj).trans ((g.mem j hj).trans (f.mem j (by simp)))⟩⟩
  exact vector_result (p := first m) rfl (by unfold first; omega)
    (vector_slice.mp data).1 (vector_slice.mp data).2

def answer (a : Instance) := List.ofFn (indicator (result a.graph a.side))

theorem computes : Realizes program (fun w a s => stored a.graph w a.side s)
    (slice 13 vectorEnc) answer (fun a => budget a.graph a.side) (fun _ _ => True) := by
  intro w a s h
  obtain ⟨t,run,_,out,_⟩ := call a.graph a.side h
  exact ⟨t,run,out,trivial⟩

def worst (n m : ℕ) := 17*m+6*n+31 + price n m + 2^n * (price n m+2)

theorem bound (S : Finset (Fin n)) : budget G S + 1 ≤ worst n m := by
  have h := ((search G).bounded (fun _ => price n m + 2) _ (fun _ _ => le_rfl) S).trans
    (Nat.mul_le_mul_right _ (rank_bound G S))
  unfold budget worst
  omega

theorem work : UniformComputableInO encoding vectorEnc answer (fun a => worst a.n a.m) id
    (fun a w => Cslib.WordRAM.logWidth 8 (a.n+a.m+1) ≤ w) := by
  apply computes.workAt (c := 1) (by decide) (by decide) (fun a _ hw _ => start a hw)
  intro a
  simpa only [Nat.one_mul,id] using bound a.graph a.side

theorem run (a : Instance) (hw : Cslib.WordRAM.logWidth 8 (a.n+a.m+1) ≤ w) :
    ∃ j, ExecutesSlice (M := real) w (program.program 13)
      (.initList (.inl 0) (encoding.encode a)) (vectorEnc.encode (answer a)) j ∧
        j ≤ budget a.graph a.side + 1 :=
  computes.executesSlice (a := a) (start a hw) (lt_of_lt_of_le (by decide : program.size < 2^8)
    (Nat.pow_le_pow_right (by decide) (space_of_width hw).1))

end
end UniformCut.RAM.Improve.Search

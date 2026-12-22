import Algorithms.Cut.Uniform.LocalSearch.Step
import Algorithms.Machine.RAM.Loop

/-! One complete coordinate-descent pass on the original graph. The
membership array is the only writable memory. The postcondition is the
input convention for another call, with no register precondition. -/
namespace UniformCut.RAM.Improve
open GraphAlgorithms Cut MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
variable {n m w : ℕ} {s : D} (G : GraphAlgorithms.Graph n m)

def body : Block := .seq toggle <| .seq evaluate <| .seq decideMove (.op (.alu .wordAdd 13 ![13,3]))
def visit : Block := .loop (belowLength 13 1) body
def program : Block :=
  .seq evaluate <| .seq commit <| .seq (.op (.const 13 (.word 0))) <|
    .seq visit (.op (.alu .wordSub 13 ![6,3]))

def live (i : ℕ) : Rep real 24 (Finset (Fin n)) := fun w S s =>
  6 ≤ w ∧ m*3+2+n < 2^w ∧ Live G S i (sparsity G S) s

theorem body_spec (i : ℕ) (hi : i < n) :
    Realizes body (live G i) (live G (i+1)) (fun S => step G S i)
      (fun _ => 17*m+6*n+42) (Effect n m) := by
  rintro w S s ⟨wide,fit,h⟩
  obtain ⟨d,trial,alt,f⟩ := toggle_spec h hi fit.le
  obtain ⟨e,run,ready,v,den,zero,fr⟩ := evaluate_spec wide fit.le alt.stored
  obtain ⟨t,choose,last,g⟩ := decide_spec (S := S) hi fit.le
    ⟨ready,(fr.reg 12 (by decide)).trans alt.score,(fr.reg 13 (by decide)).trans alt.idx⟩ v den zero
  have inc := exec_wordAdd (w := w) (dst := 13) last.idx last.one (by omega)
  exact ⟨_,(trial.within.seq (run.seq (choose.seq inc.within))).mono (by dsimp only; omega),
    ⟨wide,fit,⟨⟨last.stored,last.len,last.one,last.base⟩,last.score,rfl⟩⟩,
    ⟨by simp only [Set.mem_ofPred_eq,not_not]; rintro j rfl; exact (g.reg 14 (by simp)).trans ((fr.reg 14 (by decide)).trans (f.reg 14 (by simp))),fun j hj => (g.mem j hj).trans ((fr.mem j (by simp)).trans (f.mem j hj))⟩⟩

theorem visit_spec :
    Realizes visit (live G 0) (live G n) (pass G)
      (fun _ => n*(17*m+6*n+44)+2) (Effect n m) := by
  simpa [pass,visit] using!
    Realizes.foldRange (c := belowLength 13 1) (m := n)
      (live G) (step G) (fun _ _ => 17*m+6*n+42)
      (fun _ _ _ _ le d => belowLength_eval (by have := d.2.1; omega) le d.2.2.idx d.2.2.len)
      (body_spec G) Frame.refl (fun _ _ _ a b => a.trans b)

def stored : Rep real 24 (Finset (Fin n)) := fun w S s =>
  6 ≤ w ∧ m*3+2+n < 2^w ∧ OutputsSlice s.mem 0 (membership G S).cells

def time (n m : ℕ) := 17*m+6*n+31+n*(17*m+6*n+44)

theorem pass_spec (S : Finset (Fin n)) (h : stored G w S s) :
    ∃ t, ExecWithin w program s t (time n m) ∧ stored G w (pass G S) t ∧
      slice 13 vectorEnc w (List.ofFn (indicator (pass G S))) t ∧ Effect n m s t := by
  obtain ⟨wide,fit,mem⟩ := h
  obtain ⟨d,score,ready,v,_,_,f⟩ := evaluate_spec wide fit.le mem
  have save := commit_spec (w := w) v
  have beginScan := exec_word (s := d.set 12 (.inr (sparsity G S))) (dst := 13) (Nat.two_pow_pos w)
  obtain ⟨t,loop,⟨_,_,last⟩,g⟩ := visit_spec G w S ((d.set 12 (.inr (sparsity G S))).set 13 (.inl 0))
    ⟨wide,fit,⟨⟨ready.stored,ready.len,ready.one,ready.base⟩,rfl,rfl⟩⟩
  have ret := exec_wordSub (w := w) (dst := 13) last.base last.one (by omega) (by omega)
  have data := (MatrixAlgorithms.split (l := edges G) (r := SideData (pass G S)) last.stored).2
  rw [edge_length,zero_add] at data
  refine ⟨_,(score.seq (save.within.seq (beginScan.within.seq (loop.seq ret.within)))).mono
    (by unfold time; dsimp only; omega),⟨wide,fit,last.stored⟩,?_,
    ⟨by simp only [Set.mem_ofPred_eq,not_not]; rintro j rfl; exact (g.reg 14 (by simp)).trans (f.reg 14 (by decide)),fun j hj => (g.mem j hj).trans (f.mem j (by simp))⟩⟩
  exact vector_result (p := first m) rfl (by unfold first; omega)
    (vector_slice.mp data).1 (vector_slice.mp data).2

theorem call : Realizes program (stored G) (stored G) (pass G) (fun _ => time n m) (Effect n m) := by
  intro w S s h
  obtain ⟨t,run,out,_,fr⟩ := pass_spec G S h
  exact ⟨t,run,out,fr⟩

def answer (a : Instance) := List.ofFn (indicator (pass a.graph a.side))

theorem computes : Realizes program (fun w a s => stored a.graph w a.side s)
    (slice 13 vectorEnc) answer (fun a => time a.n a.m) (fun _ _ => True) := by
  intro w a s h
  obtain ⟨t,run,_,out,_⟩ := pass_spec a.graph a.side h
  exact ⟨t,run,out,trivial⟩

def encoding := (EnergyInput.raw.comap EnergyInput.pack EnergyInput.injective).comap input injective
def size (a : Instance) := (a.n+1)*(a.n+a.m+1)

theorem start (a : Instance) (hw : Cslib.WordRAM.logWidth 8 (a.n+a.m+1) ≤ w) :
    stored a.graph w a.side (initial (encoding.encode a)) := by
  obtain ⟨wide,fit⟩ := space_of_width hw
  exact ⟨(by decide : 6 ≤ 8).trans wide,by omega,initial_slice _⟩

theorem work : UniformComputableInO encoding vectorEnc answer size id
    (fun a w => Cslib.WordRAM.logWidth 8 (a.n+a.m+1) ≤ w) := by
  apply computes.workAt (c := 44) (by decide) (by decide) (fun a _ hw _ => start a hw)
  intro a
  unfold id size time
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,Nat.mul_left_comm a.n 17,
    Nat.mul_left_comm a.n 6]
  omega

theorem run (a : Instance) (hw : Cslib.WordRAM.logWidth 8 (a.n+a.m+1) ≤ w) :
    ∃ j, ExecutesSlice (M := real) w (program.program 13)
      (.initList (.inl 0) (encoding.encode a)) (vectorEnc.encode (answer a)) j ∧ j ≤ time a.n a.m+1 :=
  computes.executesSlice (a := a) (start a hw) (lt_of_lt_of_le (by decide : program.size < 2^8)
    (Nat.pow_le_pow_right (by decide) (space_of_width hw).1))

end
end UniformCut.RAM.Improve

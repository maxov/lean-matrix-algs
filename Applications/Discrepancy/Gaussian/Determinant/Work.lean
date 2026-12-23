import Applications.Discrepancy.Gaussian.Determinant.Input

/-! The uniform determinant function on raw complex rational data.
The cubic bound includes loading the input header, all pivot scans,
minor writes, control, the returned pair and halt. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k lo hi : ℕ} {s a t : X}
    {x y z : G} {A : Table n} {B : Table (n+1)} {c : Fin (n+1)}

abbrev output : ValueEncoding Q G := encProd Rational.scalar Rational.scalar

def finish : Prog :=
  .seq (.op (.const 0 (.word 0))) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.store 0 26)) (.op (.store 1 27))

theorem finish_spec (h : Pair s 26 27 x) (fit : 2 < 2^w) :
    ∃ t, Exec w finish s t 4 ∧ slice 0 output w x t := by
  let a := (s.set 0 (.inl 0)).set 1 (.inl 1)
  have re : Exec (M := Q) w (.op (.store 0 26)) a (a.write 0 (.inr x.1)) 1 := by
    have go := Exec.store (k := w) (x := a) (addr := 0) (src := 26) (a := 0)
      (by simp [a,address,Data.set]) (by simp [a,Data.set,h.1,admissible])
    rwa [show a.regs 26 = .inr x.1 from h.1] at go
  let b := a.write 0 (.inr x.1)
  have im : Exec (M := Q) w (.op (.store 1 27)) b (b.write 1 (.inr x.2)) 1 := by
    have go := Exec.store (k := w) (x := b) (addr := 1) (src := 27) (a := 1)
      (by simp [b,a,address,Data.write,Data.set,show 1 < 2^w by omega])
      (by simp [b,a,Data.write,Data.set,h.2,admissible])
    rwa [show b.regs 27 = .inr x.2 from h.2] at go
  refine ⟨_,thenDo 3 (exec_word (Nat.two_pow_pos w)) <|
    thenDo 2 (exec_word (by omega : 1 < 2^w)) (re.seq im),0,rfl,Nat.two_pow_pos _,?_,?_,?_⟩
  · exact fit.le
  · change OutputsSlice (V := ℕ ⊕ ℚ) _ 0 [.inr x.1,.inr x.2]
    rw [outputsSlice_cons,outputsSlice_cons]
    exact ⟨by simp [Data.write,b],by simp [Data.write],fun _ h => False.elim (by simp at h)⟩
  · intro v hv
    change v ∈ [.inr x.1,.inr x.2] at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl <;> rfl

def program : Prog := .seq setup (.seq det finish)
def budget (n : ℕ) := 8+((1+(1+loopCost n))+4)

def entryRep : Rep Q 48 Request := fun w x s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (input.encode x) ∧ last x.n < 2^w

theorem realizes : Realizes program entryRep (slice 0 output) (fun x => evaluate x.A)
    (fun x => budget x.n) (fun _ _ => True) := by
  rintro w ⟨n,A⟩ s ⟨zero,cells,fit⟩
  change last n < 2^w at fit
  obtain ⟨a,start,args,mat⟩ := setup_spec (A := A) zero cells fit
  obtain ⟨b,run,value,_⟩ := det_spec (layout fit) args mat
  obtain ⟨t,put,result⟩ := finish_spec value (by unfold last second work imag at fit; omega : 2 < 2^w)
  exact ⟨_,start.within.seq (run.seq put.within),result,trivial⟩

theorem time (n : ℕ) : budget n+1 = 16*n^3+35*n+17 := by unfold budget loopCost; ring

theorem pc : program.size < 2^9 := by decide

theorem room (hw : Cslib.WordRAM.logWidth 9 n ≤ w) : last n < 2^w := by
  have h := MatrixAlgorithms.Elimination.square_space (n := n) (w := w)
    ((Nat.mul_le_mul_right _ (by decide : 8 ≤ 9)).trans hw)
  unfold last second work imag
  ring_nf at h ⊢
  omega

theorem determinant_work : UniformComputableInOLogWord input output (fun x => evaluate x.A)
    Request.n (fun n => (n+1)^3) := by
  apply realizes.work (by decide) pc (by decide : 0 < 17)
  · exact fun _ _ hw _ => ⟨rfl,State.outputsSlice_initList _ _ rfl,room hw⟩
  · intro x; rw [time]; ring_nf; omega

theorem execute (A : Table n) (hw : Cslib.WordRAM.logWidth 9 n ≤ w) :
    ∃ t, ExecutesSlice w (program.program 0) (.initList (.inl 0) (input.encode ⟨n,A⟩))
      (output.encode (evaluate A)) t ∧ t ≤ 16*n^3+35*n+17 := by
  rw [← time]
  exact realizes.executesSlice (a := ⟨n,A⟩)
    (s := (State.initList (M := Q) (.inl 0) (input.encode ⟨n,A⟩)).data)
    ⟨rfl,State.outputsSlice_initList _ _ rfl,room hw⟩
    (pc.trans_le (Nat.pow_le_pow_right (by decide)
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw)))

end
end MatrixDiscrepancy.Gaussian.Exact.RAM

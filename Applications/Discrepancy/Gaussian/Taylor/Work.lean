import Applications.Discrepancy.Gaussian.Taylor.Setup

/-! A complete sign test from the original matrix, with no promise
needed for execution. Hermiticity is used only for interpretation. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Translate
open MatrixDiscrepancy.Gaussian.Exact.Translation
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q i j k : ℕ} {s a t : X} {A : Table n}
    {x : ℚ} {v : Vector G m} {c : Fin m}

def result : ValueEncoding Q Bool := encBool

def emit : Prog := .seq (.op (.const 0 (.word 0))) (.op (.store 0 40))

theorem emit_spec {flag : Bool} (fit : 1 < 2^w) (bit : s.regs 40 = .inl flag.toNat) :
    ∃ t, Exec w emit s t 2 ∧ slice 0 result w flag t := by
  have le : flag.toNat < 2^w := by
    cases flag
    · exact Nat.two_pow_pos w
    · exact fit
  let a := s.set 0 (.inl 0)
  have go := Exec.store (k := w) (x := a) (addr := 0) (src := 40) (a := 0)
    (by simp [address,a,Data.set]) (by simp [a,Data.set,bit,admissible,le])
  rw [show a.regs 40 = .inl flag.toNat from bit] at go
  refine ⟨_,thenDo 1 (exec_word (Nat.two_pow_pos w)) go,0,rfl,Nat.two_pow_pos w,?_,?_,?_⟩
  · rw [result,encBool_encode]; exact fit.le
  · rw [result,encBool_encode,outputsSlice_cons]
    exact ⟨by simp [Data.write],fun _ h => False.elim (by simp at h)⟩
  · intro v hv
    rw [result,encBool_encode,List.mem_singleton] at hv
    subst v
    exact decide_eq_true le

def test : Prog :=
  .seq flip <| .seq build <| .seq (.op (.const 41 (.rational 0))) (.seq query emit)
def budget (n : ℕ) := flipCost n+((Interpolation.budget n+3)+(1+((1+cost (n+1))+2)))

def start : Rep Q 48 Request := fun w a s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (input.encode a) ∧
  Cslib.WordRAM.logWidth 11 a.n ≤ w

theorem test_spec : Realizes test start (slice 0 result) (fun a => psd a.A)
    (fun a => budget a.n) (fun _ _ => True) := by
  rintro w ⟨n,A⟩ s ⟨zero,cells,hw⟩
  have fit := RAM.room ((Nat.mul_le_mul_right _ (by decide : 9 ≤ 11)).trans hw)
  obtain ⟨a,negate,reset,data⟩ := flip_spec (A := A) zero cells fit
  obtain ⟨b,p,q,make,h⟩ := build_spec (A := -A) reset data hw
  let u := b.set 41 (.inr 0)
  have f : Frame {41} ∅ b u := Frame.set ..
  obtain ⟨v,check,bit,_⟩ := query_spec (A := -A) (x := 0) (h.keep f (by decide)) rfl
  rw [← scale_eq,zero_mul,psd_eq] at bit
  obtain ⟨t,write,out⟩ := emit_spec (flag := psd A) (layout fit).one bit
  exact ⟨_,negate.within.seq (make.seq (exec_zero.within.seq (check.seq write.within))),out,trivial⟩

theorem time (n : ℕ) : budget n+1 = 16*n^4+85*n^3+290*n^2+421*n+359 := by
  have h := Interpolation.time n
  unfold budget flipCost negTime
  rw [query_time]
  ring_nf at h ⊢
  omega

theorem pc : test.size < 2^11 := by decide

theorem psd_work : UniformComputableInOLogWord input result (fun a => psd a.A)
    Request.n (fun n => (n+1)^4) := by
  apply test_spec.work (by decide) pc (by decide : 0 < 359)
  · exact fun _ _ hw _ => ⟨rfl,State.outputsSlice_initList _ _ rfl,hw⟩
  · intro a; rw [time]; ring_nf; omega

theorem execute (A : Table n) (hw : Cslib.WordRAM.logWidth 11 n ≤ w) :
    ∃ t, ExecutesSlice w (test.program 0) (.initList (.inl 0) (input.encode ⟨n,A⟩))
      (result.encode (psd A)) t ∧ t ≤ 16*n^4+85*n^3+290*n^2+421*n+359 := by
  rw [← time]
  exact test_spec.executesSlice (a := ⟨n,A⟩)
    (s := (State.initList (M := Q) (.inl 0) (input.encode ⟨n,A⟩)).data)
    ⟨rfl,State.outputsSlice_initList _ _ rfl,hw⟩
    (pc.trans_le (Nat.pow_le_pow_right (by decide)
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw)))

open scoped ComplexOrder MatrixOrder in
theorem decides (h : (A.map embed).IsHermitian) (hw : Cslib.WordRAM.logWidth 11 n ≤ w) :
    ∃ b t, ExecutesSlice w (test.program 0) (.initList (.inl 0) (input.encode ⟨n,A⟩))
      (result.encode b) t ∧ t ≤ budget n+1 ∧ (b = true ↔ 0 ≤ A.map embed) := by
  obtain ⟨t,run,le⟩ := execute A hw
  exact ⟨_,_,run,by rwa [time],psd_correct h⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Translate

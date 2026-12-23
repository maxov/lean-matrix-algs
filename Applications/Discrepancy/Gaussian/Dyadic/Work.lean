import Applications.Discrepancy.Gaussian.Dyadic.Loop

/-! The only variable-sized inputs are the two raw component arrays.
The running time depends on trace height, the address width only on n. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Dyadic
open MatrixDiscrepancy.Scale Translate
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q i j k H : ℕ} {s a t : X} {A : Table n} {x : ℚ}

def algorithm : Prog :=
  .seq run <| .seq (.op (.const 0 (.word 0))) (.op (.store 0 43))

def start : Rep Q 48 Request := fun w a s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (input.encode a) ∧
  Cslib.WordRAM.logWidth 11 a.n ≤ w

theorem realizes : Realizes algorithm start (slice 0 Rational.scalar) (fun a => search a.A)
    (fun a => budget a.n (searchHeight a.A)+(1+1)) (fun _ _ => True) := by
  rintro w ⟨n,A⟩ s ⟨zero,cells,hw⟩
  obtain ⟨a,go,out⟩ := run_spec (A := A) zero cells hw
  obtain ⟨t,write,result,_⟩ := storeScalar (K := ℚ) 0 43 w (search A)
    (a.set 0 (.inl 0)) ⟨rfl,out⟩
  exact ⟨_,go.seq ((exec_word (Nat.two_pow_pos w)).within.seq write),result,trivial⟩

def time (n H : ℕ) :=
  16*n^4+85*n^3+376*n^2+715*n+660+H*(34*n^2+98*n+136)+23*H^2

theorem charged (n H : ℕ) : budget n H+(1+1)+1 = time n H := by
  have h := Interpolation.time n
  unfold time budget rangeCost doubleCost loopTime proposalTime calls
  rw [query_time]
  ring_nf at h ⊢
  omega

theorem pc : algorithm.size < 2^11 := by decide

def size (a : Request) := a.n*a.n+a.n+searchHeight a.A

theorem search_work : UniformComputableInOLogWord input Rational.scalar (fun a => search a.A)
    size (fun m => (m+1)^2) := by
  apply realizes.work (by decide) pc (by decide : 0 < 660)
  · intro a w hw _
    exact ⟨rfl,State.outputsSlice_initList _ _ rfl,
      (Cslib.WordRAM.logWidth_mono le_rfl (show a.n ≤ size a by unfold size; omega)).trans hw⟩
  · intro a; rw [charged]; unfold time size; ring_nf; omega

theorem execute (A : Table n) (hw : Cslib.WordRAM.logWidth 11 n ≤ w) :
    ∃ t, ExecutesSlice w (algorithm.program 0) (.initList (.inl 0) (input.encode ⟨n,A⟩))
      (Rational.scalar.encode (search A)) t ∧ t ≤ time n (searchHeight A) := by
  rw [← charged]
  exact realizes.executesSlice (a := ⟨n,A⟩)
    (s := (State.initList (M := Q) (.inl 0) (input.encode ⟨n,A⟩)).data)
    ⟨rfl,State.outputsSlice_initList _ _ rfl,hw⟩
    (pc.trans_le (Nat.pow_le_pow_right (by decide)
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw)))

open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder in
theorem approximates (hs : 0 ≤ A.map embed) (hn : A.map embed ≠ 0)
    (hw : Cslib.WordRAM.logWidth 11 n ≤ w) :
    ∃ x t, ExecutesSlice w (algorithm.program 0) (.initList (.inl 0) (input.encode ⟨n,A⟩))
      (Rational.scalar.encode x) t ∧ t ≤ time n (searchHeight A) ∧
      0 < (x : ℝ) ∧ 99/100 * Real.sqrt ‖A.map embed‖ ≤ (x : ℝ) ∧ (x : ℝ) ≤ Real.sqrt ‖A.map embed‖ := by
  obtain ⟨t,go,le⟩ := execute A hw
  exact ⟨_,_,go,le,search_correct hs hn⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Dyadic

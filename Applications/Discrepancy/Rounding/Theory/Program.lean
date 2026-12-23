import Applications.Discrepancy.Signing.Theory.Freeze
import Applications.Discrepancy.Progress.Theory.Run

/-!
# The matrix search state and the freeze operation

The active index type shrinks when a sign is frozen. A reconstruction
function extends any signing of the surviving coordinates to an output.
Its specification only uses the residual upper bound K.
-/
namespace MatrixDiscrepancy.Algorithm
open Matrix StepCount
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
noncomputable section
variable {δ γ : Type} [Fintype δ] [DecidableEq δ] {goal : γ → Prop} {p b : ℕ}

structure State (δ : Type) [Fintype δ] [DecidableEq δ] (goal : γ → Prop) (p b : ℕ) where
  I : Type
  [ft : Fintype I]
  [de : DecidableEq I]
  enum : Fin (Fintype.card I) ≃ I
  B : I → Matrix δ δ ℂ
  herm : ∀ i, (B i).IsHermitian
  small : ∀ i, ‖B i‖ ≤ 1
  A : ∀ i, SpectralCap (B i) p
  K : Matrix δ δ ℂ
  x : I → ℝ
  r : I → ℝ
  M : Matrix δ δ ℂ
  feas : Feas A K x r M
  size : 4 * Fintype.card I ≤ b
  finish : (I → ℝ) → γ
  sound : ∀ s, (∀ i, s i = 1 ∨ s i = -1) → (∑ i, s i • B i) ≤ K → goal (finish s)

attribute [instance] State.ft State.de

structure Budget (δ : Type) [Fintype δ] (p b : ℕ) : Prop where
  large : 18 ≤ b
  dim : Fintype.card δ ≤ b
  order : 2 ≤ p
  le : p ≤ b

omit [DecidableEq δ] in
theorem Budget.lb (q : Budget δ p b) : (18 : ℝ) ≤ b := by exact_mod_cast q.large
omit [DecidableEq δ] in
theorem Budget.db (q : Budget δ p b) : (Fintype.card δ : ℝ) ≤ b := by exact_mod_cast q.dim
omit [DecidableEq δ] in
theorem Budget.pb (q : Budget δ p b) : (p : ℝ) ≤ b := by exact_mod_cast q.le

namespace State
variable (a : State δ goal p b)
def pot := value a.A a.x a.r a.M
def done := decide (Fintype.card a.I = 0)
def output := a.finish (fun _ => 1)

theorem terminal (hd : a.done = true) : goal a.output := by
  have h : Fintype.card a.I = 0 := of_decide_eq_true hd
  have : IsEmpty a.I := Fintype.card_eq_zero_iff.mp h
  apply a.sound _ (fun _ => Or.inl rfl)
  have hle := a.feas.margin
  rw [Finset.sum_of_isEmpty, add_zero] at hle
  rw [Finset.sum_of_isEmpty]
  exact a.feas.pd.posSemidef.nonneg.trans hle

theorem nonneg : 0 ≤ a.pot := by
  refine add_nonneg (moment_nonneg a.feas.pd) (Finset.sum_nonneg fun i _ => ?_)
  exact add_nonneg (a.feas.pos i).le (inv_nonneg.mpr (a.feas.slack i).le)

def move (y s : a.I → ℝ) (N : Matrix δ δ ℂ) (hf : Feas a.A a.K y s N) :
    State δ goal p b := { a with x := y, r := s, M := N, feas := hf }

theorem card_drop (i : a.I) : Fintype.card {j : a.I // j ≠ i} + 1 = Fintype.card a.I := by
  have hp : 0 < Fintype.card a.I := Fintype.card_pos_iff.mpr ⟨i⟩
  simp [Nat.sub_add_cancel hp]

/-- Skip precisely the position of the index being removed. -/
def dropEnum (i : a.I) : Fin (Fintype.card {j : a.I // j ≠ i}) ≃ {j : a.I // j ≠ i} :=
  let e := (finCongr (a.card_drop i)).trans a.enum
  (finSuccAboveEquiv (e.symm i)).trans (Equiv.subtypeEquiv e fun _ => not_congr e.eq_symm_apply)

/-- Positions in the shorter enumeration occur in increasing order in
the original enumeration. -/
theorem dropEnum_strictMono (i : a.I) :
    StrictMono (fun j => a.enum.symm (a.dropEnum i j).val) := by
  let e := (finCongr (a.card_drop i)).trans a.enum
  intro j k hj
  change a.enum.symm (a.enum (finCongr (a.card_drop i) ((e.symm i).succAbove j))) <
    a.enum.symm (a.enum (finCongr (a.card_drop i) ((e.symm i).succAbove k)))
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact Fin.strictMono_succAbove (e.symm i) hj

def drop (i : a.I) (w η : ℝ) (hw : w = 1 ∨ w = -1)
    (hf : Feas (B := fun j : {j // j ≠ i} => a.B j.val) (fun j => a.A j.val)
      (a.K - w • a.B i) (fun j => a.x j.val) (fun j => a.r j.val)
      (a.M - η • (1 : Matrix δ δ ℂ))) :
    State δ goal p b where
  I := {j // j ≠ i}
  enum := a.dropEnum i
  B j := a.B j.val
  herm j := a.herm j.val
  small j := a.small j.val
  A j := a.A j.val
  K := a.K - w • a.B i
  x j := a.x j.val
  r j := a.r j.val
  M := a.M - η • 1
  feas := hf
  size := (Nat.mul_le_mul_left 4 (Fintype.card_subtype_le _)).trans a.size
  finish s := a.finish fun j => if hj : j ≠ i then s ⟨j,hj⟩ else w
  sound s hs he := by
    let g : a.I → ℝ := fun j => if hj : j ≠ i then s ⟨j,hj⟩ else w
    apply a.sound g
    · intro j
      dsimp [g]
      split
      · apply hs
      · exact hw
    have hdel : (∑ j, g j • a.B j) =
        g i • a.B i + ∑ j : {j // j ≠ i}, g j.val • a.B j.val := by
      simpa using (Fintype.sum_subtype_add_sum_subtype (fun j => j = i)
        (fun j => g j • a.B j)).symm
    rw [hdel]
    have hi : g i = w := dite_eq_right (not_not.mpr rfl)
    have hj (j : {j // j ≠ i}) : g j.val = s j := dite_eq_left j.property
    simp only [hi, hj]
    exact le_sub_iff_add_le'.mp he

def Near (k : ℕ) := ∃ i, |a.x i| + step k > 1

def nearSet (k : ℕ) : Finset (Fin (Fintype.card a.I)) :=
  Finset.univ.filter (fun j => |a.x (a.enum j)| + step k > 1)

theorem nearSet_nonempty {k : ℕ} (hn : a.Near k) : (a.nearSet k).Nonempty := by
  obtain ⟨i,hi⟩ := hn
  exact ⟨a.enum.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩⟩

/-- First eligible coordinate in the inherited order. -/
def firstNear {k : ℕ} (hn : a.Near k) : a.I :=
  a.enum ((a.nearSet k).min' (a.nearSet_nonempty hn))

theorem firstNear_valid {k : ℕ} (hn : a.Near k) : |a.x (a.firstNear hn)| + step k > 1 :=
  (Finset.mem_filter.mp ((a.nearSet k).min'_mem (a.nearSet_nonempty hn))).2

theorem firstNear_min {k : ℕ} (hn : a.Near k) (i : a.I) (hi : |a.x i| + step k > 1) :
    a.enum.symm (a.firstNear hn) ≤ a.enum.symm i := by
  rw [firstNear, Equiv.symm_apply_apply]
  exact Finset.min'_le _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hi⟩)

def snapSign (i : a.I) : ℝ := if 0 ≤ a.x i then 1 else -1

theorem snap {k : ℕ} (hn : a.Near k) :
    let i := a.firstNear hn
    let w := a.snapSign i
    (w = 1 ∨ w = -1) ∧ |a.x i - w| ≤ step k := by
  have hi := a.firstNear_valid hn
  obtain ⟨hl,hr⟩ := abs_le.mp (a.feas.cube (a.firstNear hn))
  dsimp only [snapSign]
  split
  · rename_i h
    rw [abs_of_nonneg h] at hi
    exact ⟨Or.inl rfl, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rename_i h
    rw [abs_of_nonpos (le_of_not_ge h)] at hi
    exact ⟨Or.inr rfl, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- The function chooses the coordinate first. The analytic witnesses
are used solely for feasibility and for the progress proof. -/
def freeze (q : Budget δ p b) (hv : a.pot ≤ b) (k : ℕ)
    (hs : step k ≤ 1 / (2 * (b:ℝ)^9)) (hn : a.Near k) :
    {y : State δ goal p b // ∃ f, DiskModel b f ∧ realPath f 0 = a.pot ∧
      y.pot ≤ realPath f (step k) - 8} := by
  let i := a.firstNear hn
  let w := a.snapSign i
  have hw := a.snap hn
  have h := freeze_trial a.feas hv q.lb q.db q.order q.pb i (a.herm i) (a.small i)
    (step_pos k) hs hw.2
  exact ⟨a.drop i w (step k) hw.1 h.1, h.2⟩
end State
end
end MatrixDiscrepancy.Algorithm

module
public import Algorithms.Machine.Randomness.Online.Bound
public import Algorithms.Foundations.Probability.Continuation
import Mathlib.Tactic.Linarith

/-! Exact sampling at a fixed machine width. After a rejected cell, the
machine retains its endpoints and asks for a fresh digit. The predicate
`ready` can include a register frame and any invariant of the caller. -/
@[expose] public section
namespace RAMLib.Online.Bound
open Cslib Random
noncomputable section
variable {σ α β : Type} [Fintype β] {s : Source} {step : σ → Action s σ α}
    {x : σ} {v : Score α} {H T D : ℕ} {fee extra : ℝ} {f : β → ℝ} {P : Partition β}

/-- No deadline is needed for a bound on continuation cost. The retry
proof decreases the external horizon, even for an infinite digit stream. -/
theorem retry (slow : v.deadline = false)
    (ready : {d : ℕ} → Fin d → σ → Prop)
    (one : ∀ {K d}, K < H → ∀ (j : Fin d) (y : σ), ready j y → P.certify j = none →
      ∃ k, step y = .draw k ∧ ∀ a : s.Digit,
        (∀ z, ready (extend j a) z → P.certify (extend j a) = none →
          Bound step v z K 0 (P.debt (2^s.bits) fee f K (extend j a))) →
        Bound step v (k a) K 0
          ((fee - v.pay (s.cost+1) 1) +
            P.value f (P.debt (2^s.bits) fee f K) (extend j a)))
    (j : Fin D) (start : ready j x) (miss : P.certify j = none) :
    Bound step v x H 0 (P.debt (2^s.bits) fee f H j) := by
  induction H generalizing x D with
  | zero => exact empty slow
  | succ H ih =>
    obtain ⟨k,drawStep,children⟩ := one (K := H) (by omega) j x start miss
    let next := fun a : s.Digit =>
      (fee - v.pay (s.cost+1) 1) + P.value f (P.debt (2^s.bits) fee f H) (extend j a)
    have sub (a : s.Digit) : Bound step v (k a) (H+1-1) 0 (next a) :=
      children a fun _ h e => ih (fun hk => one (by omega)) _ h e
    have move := draw drawStep sub
    refine (move.relax (U := 0) slow).mono le_rfl le_rfl ?_
    unfold next
    rw [mean_add,mean_const,Partition.debt]
    linarith

/-- A fast first lookup followed by a potentially more expensive exact
continuation. The deadline proof may charge one on every unresolved prefix.
For exact execution, only the actual retry cost needs to be bounded. -/
theorem sample {k : s.Digit → σ} (e : step x = .draw k) (wide : 1 < 2^s.bits)
    (pos : ∀ i, 0 ≤ f i) (nf : 0 ≤ fee) (ne : 0 ≤ extra)
    (hit : ∀ j i, P.certify j = some i → Bound step v (k j) (H-1) T (f i))
    (miss : ∀ j, P.certify j = none → Bound step v (k j) (H-1) T
      (extra + P.debt (2^s.bits) fee f (H-1) j)) :
    Bound step v x H (s.cost+1+T)
      (v.pay (s.cost+1) 1 + (P.payoff f + Partition.reserve β fee (2^s.bits) +
        extra * (Fintype.card β * (2/(↑(2^s.bits:ℕ):ℝ))))) := by
  let g := P.debt (2^s.bits) fee f
  let u (j : s.Digit) := P.value f (fun a => extra + g (H-1) a) j
  have sub (j : s.Digit) : Bound step v (k j) (H-1) T (u j) := by
    unfold u Partition.value
    cases a : P.certify j with
    | some i => exact hit j i a
    | none => exact miss j a
  have b := draw (H := H) e sub
  apply b.mono le_rfl le_rfl
  exact add_le_add le_rfl (P.first_digit wide nf pos (P.debt (2^s.bits) fee f)
    (fun _ _ => le_rfl) (fun _ {_} _ _ => le_rfl) (H-1) (Nat.two_pow_pos _) u extra ne
    (fun j i a => by simp only [u,Partition.value,a,le_refl])
    (fun j a => by simp only [u,Partition.value,a,g,le_refl]))

end
end RAMLib.Online.Bound

module

public import AlgorithmMath.Foundations.Probability.Dyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Expected bits and a tail bound for the first certified prefix.
Only unresolved branches consume another bit. -/
@[expose] public section
namespace RAMLib.Random.Partition
open Finset
noncomputable section
variable {β : Type} [Fintype β] (P : Partition β)

def used : {b : ℕ} → Bits b → ℕ
  | 0, _ => 0
  | b+1, x =>
    let y : Bits b := fun j => x j.castSucc
    used y + (P.sample y).isNone.toNat

theorem used_le {b : ℕ} (x : Bits b) : P.used x ≤ b := by
  induction b with
  | zero => exact le_rfl
  | succ b ih =>
    rw [used]
    exact Nat.add_le_add (ih _) (Bool.toNat_le _)

/-- A successful prefix determines both the value and the final charge. -/
theorem stop {n b : ℕ} (h : n ≤ b) (x : Bits b) (i : β)
    (ok : P.sample (x ∘ Fin.castLE h) = some i) :
    P.sample x = some i ∧ P.used x = P.used (x ∘ Fin.castLE h) := by
  induction b, h using Nat.le_induction with
  | base => exact ⟨ok,rfl⟩
  | succ b h ih =>
    obtain ⟨v,u⟩ := ih (fun j => x j.castSucc) ok
    refine ⟨P.stable x _ v,?_⟩
    rw [used]
    dsimp only
    rw [u,v]
    rfl

variable [DecidableEq β]

theorem mean_used (b : ℕ) :
    mean (fun x : Bits (b+1) => (P.used x:ℝ)) =
      mean (fun x : Bits b => (P.used x:ℝ)) + mass (P.sample (b := b)) none := by
  let f (x : Bits b) := (P.used x:ℝ) + if P.sample x = none then (1:ℝ) else 0
  have e : (fun x : Bits (b+1) => (P.used x:ℝ)) =
      fun x => f (x ∘ Fin.castSucc) := by
    funext x
    rw [used]
    simp only [f,Function.comp_def,Nat.cast_add]
    cases P.sample (fun i : Fin b => x i.castSucc) <;> simp
  rw [e,project (Fin.castSucc_injective _) f]
  exact mean_add _ _

theorem tail {b n : ℕ} (le : n ≤ b) :
    mean (fun x : Bits b => if n < P.used x then (1:ℝ) else 0) ≤
      Fintype.card β * (2/(2:ℝ)^n) := by
  let f (y : Bits n) := if P.sample y = none then (1:ℝ) else 0
  have inj : Function.Injective (Fin.castLE le) := fun _ _ h => Fin.ext (congrArg (@Fin.val b) h)
  have h : mean f ≤ _ := P.exhausted n
  rw [← project inj f] at h
  refine (mean_mono ?_).trans h
  intro x
  unfold f
  cases e : P.sample (x ∘ Fin.castLE le) with
  | none => simp; split <;> simp
  | some i =>
    have hl := (P.stop le x i e).2.le.trans (P.used_le _)
    simp [not_lt.mpr hl]

def start (β : Type) [Fintype β] := Nat.clog 2 (Fintype.card β)

/-- At most ceiling log of the number of bins plus four bits in
expectation, uniformly in the cap and the weights. -/
theorem expected (b : ℕ) :
    mean (fun x : Bits b => (P.used x:ℝ)) ≤ (start β:ℝ) + 4 := by
  have trivial (k : ℕ) : mean (fun x : Bits k => (P.used x:ℝ)) ≤ k := by
    simpa using (mean_mono (f := fun x : Bits k => (P.used x:ℝ)) (g := fun _ => (k:ℝ))
      (fun x => by exact_mod_cast P.used_le x))
  by_cases h : b ≤ start β
  · exact (trivial _).trans (by exact_mod_cast (by omega : b ≤ start β + 4))
  have card : (Fintype.card β:ℝ) ≤ 2^start β := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card β)
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
  have bound (j : ℕ) : mean (fun x : Bits (start β+j) => (P.used x:ℝ)) +
      4/(2:ℝ)^j ≤ (start β:ℝ)+4 := by
    induction j with
    | zero => simpa using trivial (start β)
    | succ j ih =>
      have ex := P.exhausted (start β+j)
      rw [pow_add] at ex
      have hcost : mass (P.sample (b := start β+j)) none ≤ 2/(2:ℝ)^j := by
        refine ex.trans ?_
        field_simp
        exact card
      rw [← Nat.add_assoc,mean_used,pow_succ,show 4/((2:ℝ)^j*2) = 2/(2:ℝ)^j by field_simp; norm_num]
      rw [show 4/(2:ℝ)^j = 2/(2:ℝ)^j + 2/(2:ℝ)^j by ring] at ih
      exact (add_le_add_left (add_le_add_right hcost _) _).trans (by simpa [add_assoc] using ih)
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ 4/(2:ℝ)^d)).trans (bound d)

end
end RAMLib.Random.Partition

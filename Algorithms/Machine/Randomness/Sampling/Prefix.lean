module
public import Algorithms.Machine.Randomness.Sampling.Adaptive
public import Algorithms.Foundations.Probability.Weighted

/-! Early stopping with actual fair-bit queries. These laws charge just
the prefix requested. The separate fixed-width machine implementation
charges its entire buffer. -/
@[expose] public section
namespace RAMLib.Random.Partition
open Cslib Filter Topology
noncomputable section
variable {β : Type} [Fintype β] (P : Partition β)

def adaptive : Adaptive Bool β := ⟨P.sample,fun x y h => P.stable x y h⟩
def drawBits (b : ℕ) := P.adaptive.run finTwoEquiv b

def output {b : ℕ} : Adaptive.Status Bool β b → Option β
  | .inl y => some y
  | .inr _ => none

theorem draw_budget (b : ℕ) :
    (P.drawBits b).IsQueryBounded b ∧ OracleComp.QueriesSatisfy (· = 1) (P.drawBits b) :=
  P.adaptive.budget finTwoEquiv b

theorem spent_eq {b : ℕ} (x : Bits b) : P.adaptive.spent x = P.used x := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Adaptive.spent,used]
    dsimp only
    rw [ih]
    rfl

theorem measured (b : ℕ) (f : Option β → ℕ → ℝ) :
    (Meter.record (P.drawBits b) 0).expectReal (fun a => f (output a.1) a.2) =
      mean (fun x : Bits b => f (P.sample x) (P.used x)) := by
  rw [drawBits,Adaptive.law]
  apply congrArg mean
  funext x
  rw [spent_eq]
  change f (output (P.adaptive.status x)) _ = _
  unfold Adaptive.status
  change f (output (match P.sample x with | none => .inr x | some y => .inl y)) _ = _
  cases P.sample x <;> rfl

variable [DecidableEq β]

theorem expected_queries (b : ℕ) :
    (Meter.record (P.drawBits b) 0).expectReal (fun a => (a.2:ℝ)) ≤ (start β:ℝ)+4 :=
  (P.measured b (fun _ j => (j:ℝ))).le.trans (P.expected b)

theorem tail_queries {n b : ℕ} (le : n ≤ b) :
    (Meter.record (P.drawBits b) 0).expectReal (fun a => if n < a.2 then (1:ℝ) else 0) ≤
      Fintype.card β * (2/(2:ℝ)^n) :=
  (P.measured b (fun _ j => if n < j then (1:ℝ) else 0)).le.trans (P.tail le)

theorem draw_mass (b : ℕ) (y : Option β) :
    (P.drawBits b).expectReal (fun a => if output a = y then (1:ℝ) else 0) =
      mass (P.sample (b := b)) y := by
  conv_lhs => rw [← Meter.erase (P.drawBits b) 0,ProbComp.expectReal_map]
  exact P.measured b (fun a _ => if a = y then (1:ℝ) else 0)

theorem draw_exact (i : β) :
    Tendsto (fun b => (P.drawBits b).expectReal (fun a => if output a = some i then (1:ℝ) else 0))
      atTop (𝓝 (P.bin i).width) :=
  (P.exact_law i).congr (fun b => (P.draw_mass b (some i)).symm)

end
end RAMLib.Random.Partition

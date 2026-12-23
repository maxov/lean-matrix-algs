import Algorithms.Graph.FairFlow.Theory.Normalize

/-!
# Logarithmic scale in the capacity spread

The spread is the ceiling of the largest positive capacity divided by the
smallest, or zero if all capacities vanish. Multiplicity counts in the
normalized volume and the original edge count bounds that multiplicity.
-/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow
open Finset
variable {V E : Type} [Fintype V] [Fintype E] (G : Network V E)
local notation "N" => Fintype.card V
local notation "M" => Fintype.card E

def spread := (live G.cap).sup (fun e => ⌈G.cap e/G.unitCap⌉₊)

def bits := 3*((N+M+spread G+2).log2+1)+6

omit [Fintype V] in
theorem volume_le : ⌈2 * ∑ i, G.normalized.cap i⌉₊ ≤ 2*(M*spread G) := by
  have count : Fintype.card ↥(live G.cap) ≤ M :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  have small : ∑ i, G.normalized.cap i ≤ (M:ℝ) * spread G := by
    apply le_trans (sum_le_sum (g := fun _ => (spread G:ℝ)) (fun i _ => ?_))
    · rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (Nat.cast_nonneg _)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_sup (f := fun e => ⌈G.cap e/G.unitCap⌉₊) i.property))
  apply Nat.ceil_le.mpr
  push_cast
  exact mul_le_mul_of_nonneg_left small (by norm_num)

private theorem scale_bound {n m c v : ℕ} (vol : v ≤ 2*(m*c)) :
    let b := (4*n^3+v).log2+1
    (n+m+2^b).log2+2 ≤ 3*((n+m+c+2).log2+1)+6 := by
  let x := n+m+c+2
  let a := x.log2+1
  let t := 2^a
  have xt : x < t := Nat.lt_log2_self
  have nt : n ≤ t := by unfold x at xt; omega
  have mt : m ≤ t := by unfold x at xt; omega
  have ct : c ≤ t := by unfold x at xt; omega
  have tp : 0 < t := by omega
  have cube : t^2 ≤ t^3 := Nat.pow_le_pow_right tp (by decide)
  have edge : m*c ≤ t^3 := (Nat.mul_le_mul mt ct).trans (by rw [← sq]; exact cube)
  have vt : 4*n^3 + v < 2^(3*a+3) := by
    rw [pow_add,mul_comm 3,pow_mul]
    have lo : 0 < t^3 := by positivity
    have hi := Nat.pow_le_pow_left nt 3
    unfold t at *
    omega
  intro b
  have le : b ≤ 3*a+3 := by
    apply Nat.succ_le_of_lt
    by_cases z : 4*n^3+v = 0
    · simp [z]
    exact (Nat.log2_lt z).mpr vt
  have nz : n+m+2^b ≠ 0 := by positivity
  have upper : (n+m+2^b).log2 < 3*a+4 := by
    rw [Nat.log2_lt nz,pow_succ 2 (3*a+3)]
    have big := Nat.pow_le_pow_right (by decide : 0 < 2) le
    have add := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : a ≤ 3*a+3)
    unfold x t at xt
    omega
  change _ ≤ 3*a+6
  omega

theorem bits_bound :
    G.autoBits+1 ≤ (N+M+2^G.autoBits).log2+2 ∧ (N+M+2^G.autoBits).log2+2 ≤ bits G := by
  refine ⟨?_,scale_bound (n := N) (volume_le G)⟩
  have le : 2^G.autoBits ≤ N+M+2^G.autoBits := Nat.le_add_left ..
  have hi := le.trans_lt (Nat.lt_log2_self (n := N+M+2^G.autoBits))
  have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hi
  omega

end GraphAlgorithms.Congestion.Network.MaxFlow

import Algorithms.Graph.MaxFlow.Fixed.Program
import Algorithms.Graph.MaxFlow.Width

/-!
# Uniform approximate maximum flow on the exact-real RAM

The code, register count and resource constants precede the network
and accuracy. The only tolerance-dependent work is in the final solve
and its setup. Sampling uses one bit per draw, with a worst-case query bound.
-/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.Fixed
open MatrixAlgorithms RAMLib RAMLib.Online RAMLib.Online.Flat
open RAMLib.Parameters (width time one_le_time)
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (G : Network V E) {r : ℕ}
local notation "N" => Fintype.card V
local notation "A" => Fintype.card (Subtype (· ∈ live G.cap))
local notation "B" => G.autoBits
local notation "M" => Fintype.card E
local notation "S" => N+M+2^B

omit [DecidableEq V] [DecidableEq E] in
private theorem room {w : ℕ} (large : wordWidth G + 2 ≤ w) :
    inputWidth B N M ≤ w ∧ COO.width M+N+3 < 2^w ∧ limit G+3 < 2^w := by
  have lower : inputWidth B N M ≤ wordWidth G := le_max_left ..
  have high := Nat.pow_le_pow_right (by decide : 0 < 2) large
  rw [pow_add] at high
  have small := (width_spec G).1
  have space : COO.width M+N+3 ≤ limit G := by
    have sep : COO.width M+67 ≤ saveBase G := (le_max_left ..).trans (le_max_right ..)
    have nn : N ≤ (B+1)*N := Nat.le_mul_of_pos_left _ (by omega)
    unfold limit Balance.stride LevelOrder.records
    omega
  omega

theorem Driver.resources (P : Driver r) (i : ℕ) : ∃ D : ℕ,
    ∀ {V E : Type} [Fintype V] [Fintype E] (G : Network V E),
    let size := Fintype.card V + Fintype.card E + 2^G.autoBits
    let w := width size D
    wordWidth G + 2 ≤ w ∧ width size i ≤ w ∧ P.code.size < 2^w := by
  obtain ⟨c,hc⟩ := logarithmic_width
  refine ⟨c+2+i+(P.code.size.log2+1),?_⟩
  intro V E _ _ G
  have fit := hc G
  have size := Nat.lt_log2_self (n := P.code.size)
  simp only [width,Nat.add_mul,Nat.mul_succ]
  rw [Nat.mul_succ] at fit
  refine ⟨by omega,by omega,size.trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩

omit [DecidableEq V] [DecidableEq E] in
private theorem uncompiled (ε : ℝ) :
    collectTime M B + (15*signCount B N+2 + (solveTime N M A B ε+1)) =
      MaxFlow.clock G (Setup.inverse ε)+30 := by
  have log : (Setup.inverse ε).log2 = Setup.exponent ε := by
    simp only [Setup.inverse,Nat.log2_eq_log_two,Nat.log_pow Nat.one_lt_two]
  simp only [MaxFlow.clock,prefixTime,collectTime,approximatorTime,approxTime,inputTime,
    solveTime,Setup.configTime,log]
  omega

theorem clock_bound (i : ℕ) (ε : ℝ) (pos : 0 < N) :
    let Y := Setup.inverse ε
    clock i N M A B ε + 9 ≤
      time (S) i * (2^560*B^51*(N+2*M+1) + queryRate B Y * ((B+1)*N+A) + 4*M + 30) := by
  let U := collectTime M B + 15*signCount B N+12
  have le : U ≤ time (S) i * U := Nat.le_mul_of_pos_left _ one_le_time
  have bound := clock_polylog G pos (Setup.inverse_pos ε)
  have eq := uncompiled G ε
  have charge : U+solveTime N M A B ε ≤
      2^560*B^51*(N+2*M+1) + queryRate B (Setup.inverse ε) * ((B+1)*N+A) + 4*M + 30 := by
    unfold U
    omega
  apply le_trans _ (Nat.mul_le_mul_left _ charge)
  rw [Nat.mul_add]
  unfold clock U at *
  omega

/-- A single fixed list of RAM instructions. The output contains a full
feasible flow in the original edge order and a separating cut certifying
its approximation. The failure event includes all faults and timeouts. -/
theorem verified : ∃ (r : ℕ) (code : Flat.Program r) (D i : ℕ),
    ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Network V E) (u v : V) (ε : ℝ), u ≠ v → 0 < ε → ε ≤ 1 →
    let n := Fintype.card V
    let m := Fintype.card E
    let k := Fintype.card ↥(live G.cap)
    let b := G.autoBits
    let y := Setup.inverse ε
    let size := n+m+2^b
    let T := clock i n m k b ε
    Correct code (D*(size.log2+1)) T G u v ε ∧
    1/ε ≤ y ∧ (y : ℝ) < 2/ε ∧
    T+9 ≤ (size.log2+2)^i * (2^560*b^51*(n+2*m+1) + queryRate b y * ((b+1)*n+k) + 4*m + 30) ∧
    signCount b n ≤ 6193152*b^4*n := by
  obtain ⟨r,i,P,compiled⟩ := Driver.exists_compiled
  obtain ⟨D,fit⟩ := P.resources i
  refine ⟨r,P.list,D,i,?_⟩
  intro V E _ _ _ _ G u v ε ne pos hi
  obtain ⟨large,scale,code⟩ := fit G
  obtain ⟨initial,graph,space⟩ := room G large
  exact ⟨P.correct compiled ne pos hi initial scale graph space code,Setup.inverse_ge ε,
    Setup.inverse_lt pos hi,clock_bound G i ε (Fintype.card_pos_iff.mpr ⟨u⟩),
    signCount_le G.normalized_input.pos _⟩

end GraphAlgorithms.Congestion.Network.MaxFlow.Fixed

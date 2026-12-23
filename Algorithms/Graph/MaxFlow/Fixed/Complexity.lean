import Algorithms.Graph.MaxFlow.Fixed.Verified
import Algorithms.Graph.MaxFlow.Theory.Spread

/-!
# Near-linear work in the graph size

Use the logarithm of graph size plus capacity spread. The first term
charges all input edges, including those with zero capacity. The term
quadratic in inverse accuracy uses only vertices and positive edges.
-/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.Fixed
open RAMLib.Online

def work (i n m k L y : ℕ) :=
  2^562*(n+m+1)*L^(i+51) + 2^147*(n+k)*L^(i+17)*(L+y.log2+4)^3*y^2

private theorem work_bound {i n m k b L y s : ℕ} (lo : b+1 ≤ L) (hi : s ≤ L) :
    s^i * (2^560*b^51*(n+2*m+1) + queryRate b y * ((b+1)*n+k) + 4*m + 30) ≤
      work i n m k L y := by
  have lp : 0 < L := by omega
  have table : (b+1)*n+k ≤ L*(n+k) := by
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ lo) (Nat.le_mul_of_pos_left _ lp)
  have build : 2^560*b^51*(n+2*m+1)+4*m+30 ≤ 2^562*L^51*(n+m+1) := by
    have p : 1 ≤ L^51 := Nat.pow_pos lp
    have a : n+2*m+1 ≤ 2*(n+m+1) := by omega
    have bnd := Nat.mul_le_mul (Nat.mul_le_mul_left (2^560)
      (Nat.pow_le_pow_left (show b ≤ L by omega) 51)) a
    rw [Nat.mul_comm 2 (n+m+1),← Nat.mul_assoc _ (n+m+1)] at bnd
    have cover : n+m+1 ≤ L^51*(n+m+1) := Nat.le_mul_of_pos_left _ p
    rw [Nat.mul_assoc (2^562)]
    rw [Nat.mul_assoc (2^560) (L^51) (n+m+1)] at bnd
    omega
  have solve : queryRate b y * ((b+1)*n+k) ≤ 2^147*L^16*(L+y.log2+4)^3*y^2*(L*(n+k)) := by
    unfold queryRate
    gcongr <;> omega
  calc
    _ ≤ L^i * (2^562*L^51*(n+m+1) + 2^147*L^16*(L+y.log2+4)^3*y^2*(L*(n+k))) := by
      apply Nat.mul_le_mul (Nat.pow_le_pow_left hi _)
      omega
    _ = _ := by
      unfold work
      rw [pow_add,pow_add]
      generalize 2^562 = c
      ring

/-- For each network there is a common width for all choices of terminals
and tolerance. The hidden exponent is independent of all inputs. -/
theorem near_linear : ∃ (r : ℕ) (code : Flat.Program r) (D i : ℕ),
    ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Network V E), ∃ w ≤ D*bits G,
    ∀ (u v : V) (ε : ℝ), u ≠ v → 0 < ε → ε ≤ 1 →
    let n := Fintype.card V
    let m := Fintype.card E
    let k := Fintype.card ↥(live G.cap)
    let y := Setup.inverse ε
    ∃ T, Correct code w T G u v ε ∧
      1/ε ≤ y ∧ (y : ℝ) < 2/ε ∧
      T+9 ≤ work i n m k (bits G) y ∧
      signCount G.autoBits n ≤ 6193152*(bits G)^4*n := by
  obtain ⟨r,code,D,i,ok⟩ := verified
  refine ⟨r,code,D,i,?_⟩
  intro V E _ _ _ _ G
  obtain ⟨low,high⟩ := bits_bound G
  refine ⟨D*((Fintype.card V+Fintype.card E+2^G.autoBits).log2+1),
    Nat.mul_le_mul_left _ (by omega),?_⟩
  intro u v ε ne pos hi
  obtain ⟨good,inv,close,bound,coins⟩ := ok G u v ε ne pos hi
  exact ⟨_,good,inv,close,bound.trans (work_bound (low.trans high) high),
    coins.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (by omega) _)))⟩

end GraphAlgorithms.Congestion.Network.MaxFlow.Fixed

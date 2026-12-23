import Algorithms.Solvers.Ellipsoid.Binary.Step
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.Nat.BinarySize

/-! Bit lengths along an ellipsoid trajectory. The common denominator after
a cut absorbs a fixed integer factor. Taking binary lengths makes the growth
per iteration additive, independently of the normals supplied by the oracle. -/
namespace MatrixAlgorithms.Ellipsoid.Binary

open Turing.MultiTapeTM Cslib Cslib.LinearAlgebra

variable {d n N L : ℕ} {R x : ℚ}

/-- A uniform bit budget for one reduced rational entry through iteration N. -/
def entryBits (R : ℚ) (d L N : ℕ) : ℕ :=
  (encRat R).length + 2 * (N * (2*d+1).size + 1) + 3 * (N * L.size + 1) + 1

private theorem numerator_bound {z : ℤ} (hp : 0 < L^n * R.den)
    (he : x = (z:ℚ) / ((L:ℚ)^n * R.den))
    (hx : |x| ≤ |R| * (2*(d:ℚ)+1)^n) :
    z.natAbs ≤ R.num.natAbs * (2*d+1)^n * L^n := by
  have hd : 0 < (L:ℚ)^n * R.den := by exact_mod_cast hp
  have hr : |R| * R.den = |(R.num : ℚ)| := by
    have h := congrArg (fun q : ℚ => |q|) R.num_div_den
    rw [abs_div, abs_of_nonneg (show (0:ℚ) ≤ R.den from Nat.cast_nonneg _)] at h
    exact ((div_eq_iff (by exact_mod_cast R.den_ne_zero)).mp h).symm
  rw [he, abs_div, abs_of_pos hd, div_le_iff₀ hd] at hx
  apply Nat.cast_le (α := ℚ) |>.mp
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_natAbs, Int.cast_abs, ← hr]
  exact hx.trans_eq (by ring)

theorem length_entry_le (hn : n ≤ N)
    (he : ∃ z : ℤ, x = (z:ℚ) / ((L:ℚ)^n * R.den))
    (hx : |x| ≤ |R| * (2*(d:ℚ)+1)^n) : (encRat x).length ≤ entryBits R d L N := by
  obtain ⟨z,he⟩ := he
  by_cases hp : 0 < L^n * R.den
  · have hz := Nat.size_le_size (numerator_bound hp he hx)
    have heq : x = Rat.divInt z (↑(L^n * R.den) : ℤ) := by
      rw [Rat.divInt_eq_div, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, he]
    rw [heq]
    refine (length_encRat_divInt_le _ _).trans ?_
    rw [length_encIntBin, length_encIntBin, Int.natAbs_natCast, entryBits, length_encRat]
    have h₁ := (Nat.size_pow_le L n).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 1)
    have h₂ := (Nat.size_pow_le (2*d+1) n).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) 1)
    have := Nat.size_mul_le (R.num.natAbs * (2*d+1)^n) (L^n)
    have := Nat.size_mul_le R.num.natAbs ((2*d+1)^n)
    have := Nat.size_mul_le (L^n) R.den
    omega
  · have hd : (L:ℚ)^n * R.den = 0 := by exact_mod_cast Nat.eq_zero_of_not_pos hp
    rw [he, hd, div_zero, length_encRat, entryBits]
    simp only [Rat.num_zero, Rat.den_zero, Int.natAbs_zero, Nat.size_zero, Nat.size_one]
    omega

/-- The encoded flag, vector, dimensions, and dense square table. -/
def stateBits (d b : ℕ) : ℕ :=
  3 + (2 * (d * (2*b+1)) + 1 +
    (2*d + 1 + (2*d + 1 + d * (2 * (d * (2*b+1)) + 1))))

theorem length_pack_le (done : Bool) (e : State d) (b : ℕ)
    (hc : ∀ i, (encRat (e.center i)).length ≤ b)
    (hf : ∀ i j, (encRat (e.factor i j)).length ≤ b) :
    (encData (pack done e)).length ≤ stateBits d b := by
  have h₁ : (encList encRat (List.ofFn e.center)).length ≤ d * (2*b+1) := by
    refine (length_encList_le _ _ (b := b) ?_).trans (by simp)
    intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact hc i
  have h₂ := RatTable.length_enc_le (RowTable.wellFormed_ofMatrix e.factor)
    (b := b) (fun i hi j hj => by
      change i < d at hi
      change j < d at hj
      rw [RowTable.entry_ofMatrix_of_lt _ hi hj]
      exact hf _ _)
  simp only [RowTable.numRows_ofMatrix, RowTable.numCols_ofMatrix] at h₂
  simp only [pack, encData, length_encProd, stateBits]
  have : (encBool done).length = 1 := rfl
  omega

theorem poly_stateBits {α : Type} {enc : α ↪ List Bool} {R : α → ℚ} {d N L : α → ℕ}
    (hd : ComputableInPolyTime d enc encUnary)
    (hN : ComputableInPolyTime N enc encUnary)
    (hR : ComputableInPolyTime R enc encRat)
    (hL : PolyBounded (fun x => (enc x).length) L) :
    PolyBounded (fun x => (enc x).length)
      (fun x => stateBits (d x) (entryBits (R x) (d x) (L x) (N x))) := by
  have h₁ := hd.polyBounded
  have h₂ := hN.polyBounded
  have h₃ := hR.polyBounded_length
  have hs₁ := hL.mono (fun x => Nat.size_le_self (L x))
  have hs₂ : PolyBounded (fun x => (enc x).length) (fun x => (2*d x+1).size) :=
    (show PolyBounded (fun x => (enc x).length) (fun x => 2*d x+1) by growth_poly).mono
      fun x => Nat.size_le_self _
  unfold stateBits entryBits
  growth_poly

end MatrixAlgorithms.Ellipsoid.Binary

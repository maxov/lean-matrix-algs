import Applications.Cut.Uniform.Trials.Decoder.Run

/-! Per-coordinate and per-batch instruction bounds. The batch time
includes the fair-bit source, both setups, and the output halt. -/
noncomputable section
namespace UniformCut.Grid.Coordinates.Decoder
open RAMLib RAMLib.Approximation RAMLib.Random.Inverse
variable {n m r : ℕ}

def total (n m r : ℕ) := time n r + (cost n m r + 1)

theorem per_coordinate (hr : 0 < r) (kind : Bool) :
    let g := grid n m r kind
    3+g.time (if kind then CDF.normal else CDF.cauchy)+3+2 ≤ 1000000000*r^3 := by
  intro g
  let e := if kind then CDF.normal else CDF.cauchy
  have h : e.cost g.terms ≤ 1000*(g.terms+1) := by
    unfold e
    split
    · exact (CDF.price _).2
    exact (CDF.price _).1
  have b : g.terms ≤ (128*r)^2 := terms_bound hr
  rw [mul_pow] at b
  have pos : 0 < r^2 := by positivity
  have s : g.bits ≤ 57*r := by change 54*r+3 ≤ _; omega
  have lim := Nat.mul_le_mul s (show (6+e.cost g.terms)+(3+2)+2 ≤ 17000000*r^2 by omega)
  rw [show 57*r*(17000000*r^2) = 969000000*r^3 by ring] at lim
  change 3+g.time e+3+2 ≤ _
  unfold Random.Inverse.Grid.time
  have : 0 < r^3 := by positivity
  omega

theorem bound (hn : 0 < n) (hr : 0 < r) :
    total n m r ≤ 100000000000*n*r^4 := by
  have a := Nat.mul_le_mul_left n (per_coordinate (m := m) (n := n) hr true)
  have b := Nat.mul_le_mul_left (72*r*n) (per_coordinate (m := m) (n := n) hr false)
  simp only [↓reduceIte,Bool.false_eq_true] at a b
  rw [show n*(1000000000*r^3) = 1000000000*(n*r^3) by ring] at a
  rw [show 72*r*n*(1000000000*r^3) = 72000000000*(n*r^4) by ring] at b
  have c := source_cost hn hr
  rw [mul_assoc] at c
  have l := Nat.mul_le_mul_left n (Nat.pow_le_pow_right hr (by decide : 3 ≤ 4))
  have k := Nat.mul_le_mul_left n (Nat.pow_le_pow_right hr (by decide : 2 ≤ 4))
  have : 0 < n*r^4 := by positivity
  have st : setupTime ≤ 100000 := by decide
  unfold total cost Random.Inverse.Grid.arrayTime
  rw [mul_assoc 100000000000]
  omega

end UniformCut.Grid.Coordinates.Decoder

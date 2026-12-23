/-
  Nontrivial cuts, their expansion, and the improvement from a successful
  sweep. The graph enumeration is complete and has no repeated vertices.
-/
import Applications.Cut.Uniform.Cut.Theory.Core
namespace UniformCut.Sides
open Std Lean.Grind CutCertificate

variable {R V E : Type}

/-- Cardinality as an element of the scalar field. -/
def count (R : Type) [Field R] (s : List V) : R := total s (fun _ => (1:R))

/-- Size of the smaller of the two sides. -/
def bal (R : Type) [Field R] [LE R] [DecidableLE R] (vs s : List V) : R :=
  if count R s ≤ count R vs - count R s then count R s else count R vs - count R s

/-- A nontrivial cut, represented by one duplicate-free side. -/
abbrev Side (R : Type) [Field R] [LE R] [LT R] [DecidableLE R] (vs : List V) :=
  {s : List V // s.Nodup ∧ 0 < bal R vs s}

variable [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R] [DecidableLE R]

theorem bal_le_left (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] [DecidableLE R] (vs s : List V) :
    bal R vs s ≤ count R s := by
  unfold bal
  split <;> grind

theorem bal_le_right (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] [DecidableLE R] (vs s : List V) :
    bal R vs s ≤ count R vs - count R s := by
  unfold bal
  split <;> grind

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem bal_pos {vs : List V} (S : Side R vs) : 0 < bal R vs S.val := S.property.2

variable [DecidableEq V]

def cost (es : List E) (u : E → R) (src dst : E → V) (s : List V) : R :=
  Current.capacity es u src dst ⟨s, 0⟩

def value (vs : List V) (es : List E) (u : E → R) (src dst : E → V)
    (S : Side R vs) : R :=
  cost es u src dst S.val * (bal R vs S.val)⁻¹

variable {vs : List V} {es : List E} {src dst : E → V}

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] [LE R] in
theorem indicator_sum (g : UniformCut.Graph vs es src dst) (s : List V) (nd : s.Nodup) :
    total vs (Current.indicator s) = count R s := by
  simpa only [Semiring.mul_one] using!
    Current.total_indicator vs s (fun _ => (1:R)) g.allV g.ndV nd

/-- Connectivity forces an edge to cross every nontrivial cut. -/
theorem crossing (g : UniformCut.Graph vs es src dst) (conn : Network.Connected es src dst)
    (S : Side R vs) :
    ∃ e, e ∈ es ∧ ¬ (src e ∈ S.val ↔ dst e ∈ S.val) := by
  apply Classical.byContradiction
  intro bad
  have same : ∀ e, e ∈ es → (src e ∈ S.val ↔ dst e ∈ S.val) := by
    intro e he
    exact Classical.byContradiction (fun h => bad ⟨e, he, h⟩)
  have pos := S.property.2
  have l := bal_le_left R vs S.val
  have r := bal_le_right R vs S.val
  have q : total vs (Current.indicator S.val) = count R S.val :=
    indicator_sum g _ S.property.1
  by_cases existsIn : ∃ i, i ∈ S.val
  · obtain ⟨i,hi⟩ := existsIn
    have all : ∀ j, j ∈ S.val := conn (fun i => i ∈ S.val) same i hi
    have eq : total vs (Current.indicator S.val) = count R vs := by
      unfold count
      apply congrArg (total vs)
      funext v
      unfold Current.indicator
      rw [ite_eq_left (all v)]
    grind
  · have eq : total vs (Current.indicator S.val) = (0:R) := by
      apply total_zero
      intro v
      unfold Current.indicator
      exact ite_eq_right (fun h => existsIn ⟨v,h⟩)
    grind

/-- Positive capacities imply positive boundary cost on every Side. -/
theorem cost_pos (g : UniformCut.Graph vs es src dst) (conn : Network.Connected es src dst)
    {u : E → R} (hu : ∀ e, 0 < u e) (S : Side R vs) :
    0 < cost es u src dst S.val := by
  obtain ⟨e,mem,cut⟩ := crossing g conn S
  have one : mag (Current.incidence src dst S.val e) = (1:R) := by
    unfold Current.incidence Current.indicator mag
    split <;> split <;> split <;> grind
  let p := fun j => mag (Current.incidence src dst S.val j) * u j
  have nn (j : E) : 0 ≤ p j :=
    OrderedRing.mul_nonneg (Current.mag_nonneg _) (Preorder.le_of_lt (hu j))
  have est := CutCertificate.term_le_total es p nn e mem
  have eq : p e = u e := by unfold p; rw [one, Semiring.one_mul]
  rw [eq] at est
  change 0 < total es p
  have := hu e
  grind

theorem value_pos (g : UniformCut.Graph vs es src dst) (conn : Network.Connected es src dst)
    {u : E → R} (hu : ∀ e, 0 < u e) (S : Side R vs) :
    0 < value vs es u src dst S :=
  OrderedRing.mul_pos (cost_pos g conn hu S) (Field.IsOrdered.inv_pos_iff.mpr S.property.2)

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem cost_scale {u c : E → R} {B H : R} (es : List E) (src dst : E → V)
    (s : List V) (scale : ∀ e, H * c e = B * u e) :
    H * cost es c src dst s = B * cost es u src dst s := by
  unfold cost Current.capacity
  rw [← total_scale, ← total_scale]
  apply congrArg (total es)
  funext e
  have := scale e
  grind

omit [IsLinearOrder R] [OrderedRing R] in
theorem value_mul (es : List E) (u : E → R) (src dst : E → V)
    (S : Side R vs) :
    value vs es u src dst S * bal R vs S.val = cost es u src dst S.val := by
  unfold value
  rw [Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt S.property.2), Semiring.mul_one]

/-- Scale by arbitrary positive H and A, preserving the target price units. -/
theorem rescale {u c : E → R} {H A : R} (S : Side R vs)
    (hH : 0 < H) (hA : 0 < A) (scale : ∀ e, H * c e = 2 * A * u e)
    (bound : cost es c src dst S.val ≤ A * bal R vs S.val) :
    2 * value vs es u src dst S ≤ H := by
  have paid := OrderedRing.mul_le_mul_of_nonneg_left bound (Preorder.le_of_lt hH)
  rw [cost_scale es src dst S.val scale] at paid
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right S.property.2).mp
  rw [Semiring.mul_assoc, value_mul]
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hA).mp
  grind

/-- The actual list returned by a sweep at threshold r. -/
def selected (vs : List V) (b : Bool) (t : V → R) (r : R) : List V :=
  vs.filter (fun i => !decide (Sweep.part b (t i) ≤ r))

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem selected_indicator (g : UniformCut.Graph vs es src dst) (b : Bool)
    (t : V → R) (r : R) :
    Current.indicator (selected vs b t r) = Sweep.side b t r := by
  funext i
  simp only [Current.indicator, selected, List.mem_filter, g.allV i, true_and,
    Sweep.side, Sweep.point]
  by_cases test : Sweep.part b (t i) ≤ r <;> simp [test]

/-- A good threshold gives an actual list with positive smaller side and
    the same boundary cost. -/
theorem good_side (g : UniformCut.Graph vs es src dst) (b : Bool)
    (t : V → R) (r : R) {c : E → R} {A : R}
    (good : Sweep.Good vs es src dst c A (Sweep.side b t r)) :
    ∃ S : Side R vs, S.val = selected vs b t r ∧
      cost es c src dst S.val ≤ A * bal R vs S.val := by
  let s := selected vs b t r
  have nd : s.Nodup := g.ndV.filter _
  have eq : (Current.indicator s : V → R) = Sweep.side b t r := selected_indicator g b t r
  have cnt : total vs (Sweep.side b t r) = count R s := by
    rw [← eq]
    exact indicator_sum g s nd
  obtain ⟨pos,half,price⟩ := good
  rw [cnt] at pos half price
  have small : count R s ≤ count R vs - count R s := by
    change 2 * count R s ≤ count R vs at half
    grind
  have sb : bal R vs s = count R s := ite_eq_left small
  have bs : 0 < bal R vs s := by rw [sb]; exact pos
  refine ⟨⟨s, nd, bs⟩, rfl, ?_⟩
  change cost es c src dst s ≤ A * bal R vs s
  rw [sb]
  unfold cost Current.capacity Current.incidence
  simp only [eq]
  have comm (e : E) : mag (Sweep.side b t r (src e) - Sweep.side b t r (dst e)) * c e =
      c e * mag (Sweep.side b t r (src e) - Sweep.side b t r (dst e)) :=
    CommRing.mul_comm _ _
  simp only [comm]
  exact price

/-- Successful slow responses reduce the incumbent expansion by at least half. -/
theorem halves (g : UniformCut.Graph vs es src dst)
    {u c : E → R} {H A : R} (hH : 0 < H) (hA : 0 < A)
    (scale : ∀ e, H * c e = 2 * A * u e)
    (found : Slow.Found vs es src dst c A) :
    ∃ S : Side R vs, 2 * value vs es u src dst S ≤ H := by
  obtain ⟨f,m,b,r,_,good⟩ := found
  obtain ⟨S,_,bound⟩ := good_side g b (fun i => f i - m) r good
  exact ⟨S, rescale S hH hA scale bound⟩

end UniformCut.Sides

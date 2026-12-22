/-
  Initialization for the one-price game (lecture p. 18).

  Center the target indicator and rescale so its largest absolute coordinate
  is the size of the LARGER side of the cut. This factor cancels exactly.
  We obtain H₀ ≤ K · φ(S) for every nontrivial competitor S, improving 2K
  in the notes. Neither target nor test cuts have to be oriented in advance.
-/
import Algorithms.Cut.Common.Theory.Certificate
namespace UniformCut.Initial
open Std Lean.Grind CutCertificate

variable {R V I : Type} [CommRing R]

def count (R : Type) [CommRing R] (xs : List V) := total xs (fun _ => (1:R))

theorem side_constant (xs : List V) (f : V → R) (x : R)
    (h : ∀ i, i ∈ xs → f i = x) : total xs f = x * count R xs := by
  unfold count
  induction xs with
  | nil => simp only [total]; grind
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self ..)
    have rest := ih (fun i hi => h i (List.mem_cons_of_mem a hi))
    simp only [total, ha, rest]
    grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

def smaller (x y : R) := if x ≤ y then x else y

def larger (x y : R) := if x ≤ y then y else x

def balance (U : Cut V R) (rest : List V) := smaller (count R U.side) (count R rest)

theorem side_bound (xs : List V) {d : V → R} {B : R} (bound : ∀ v, mag (d v) ≤ B) :
    mag (total xs d) ≤ B * count R xs := by
  have h := total_mono xs bound
  rw [total_const] at h
  exact IsPreorder.le_trans _ _ _ (mag_total xs d) h

/-- Any bounded zero-sum vector contributes at most B times the size of
    the smaller side, divided by the cut capacity. -/
theorem test_bound (vs : List V) (U : Cut V R) (rest : List V)
    (part : vs.Perm (U.side ++ rest)) (capPos : 0 ≤ U.invCap)
    {d : V → R} (zero : total vs d = 0) {B : R} (bound : ∀ v, mag (d v) ≤ B) :
    mag (U.eval d) ≤ U.invCap * (B * balance U rest) := by
  rw [total_perm part, total_append] at zero
  have inside : mag (total U.side d) ≤ B * balance U rest := by
    unfold balance smaller
    split
    · exact side_bound _ bound
    · have other := side_bound rest bound
      unfold mag at other ⊢
      split at other <;> split <;> grind
  have h := OrderedRing.mul_le_mul_of_nonneg_left inside capPos
  have eq : mag (U.eval d) = U.invCap * mag (total U.side d) := by
    have p : 0 ≤ total U.side d → 0 ≤ U.invCap * total U.side d :=
      OrderedRing.mul_nonneg capPos
    have n : total U.side d ≤ 0 → U.invCap * total U.side d ≤ 0 :=
      OrderedRing.mul_nonpos_of_nonneg_of_nonpos capPos
    by_cases hv : total U.side d ≤ 0
    · unfold Cut.eval mag
      rw [ite_eq_left (n hv), ite_eq_left hv, Ring.mul_neg]
    · have nonneg := p (show 0 ≤ total U.side d by grind)
      unfold Cut.eval mag
      rw [ite_eq_right hv]
      split <;> grind
  rw [eq]
  exact h

/-- H is any common lower bound on the expansions of the test cuts.
    Instantiate it by the minimum test expansion. The normalization of phi
    and the test lower bounds are written without division. -/
theorem initial [DecidableEq V] (vs : List V) (S : Cut V R) (other : List V)
    (test : I → Cut V R) (rest : I → List V) (K H phi : R)
    (cover : Covers vs S test K)
    (part : vs.Perm (S.side ++ other)) (disjoint : ∀ v, v ∈ other → v ∉ S.side)
    (pos : 0 < count R S.side) (otherPos : 0 < count R other)
    (testPart : ∀ i, vs.Perm ((test i).side ++ rest i))
    (capPos : ∀ i, 0 ≤ (test i).invCap)
    (phiDef : phi * S.invCap * balance S other = 1)
    (lower : ∀ i, H * (test i).invCap * balance (test i) (rest i) ≤ 1)
    (K0 : 0 ≤ K) (H0 : 0 ≤ H) (phi0 : 0 ≤ phi) :
    H ≤ K * phi := by
  let s := count R S.side
  let r := count R other
  let B := larger s r
  let d := fun v => if v ∈ S.side then r else -s
  have hp : 0 < s := pos
  have hq : 0 < r := otherPos
  have bp : 0 < B := by unfold B larger; split <;> grind
  have hSide : total S.side d = r * s := by
    apply side_constant
    intro v hv
    exact ite_eq_left hv
  have hOther : total other d = -s * r := by
    apply side_constant
    intro v hv
    exact ite_eq_right (disjoint v hv)
  have zero : total vs d = 0 := by
    rw [total_perm part, total_append, hSide, hOther]
    grind
  have bound : ∀ v, mag (d v) ≤ B := by
    intro v
    unfold d B larger mag
    split <;> split <;> split <;> grind
  obtain ⟨i, hi⟩ := cover d zero
  have testB := test_bound vs (test i) (rest i) (testPart i) (capPos i) zero bound
  have sEq : phi * S.eval d = B := by
    have eq : r * s = balance S other * B := by
      change r * s = smaller s r * larger s r
      unfold smaller larger
      split <;> grind
    unfold Cut.eval
    rw [hSide, eq, ← Semiring.mul_assoc, ← Semiring.mul_assoc, phiDef, Semiring.one_mul]
  have here : S.eval d ≤ mag (S.eval d) := by unfold mag; split <;> grind
  have a := OrderedRing.mul_le_mul_of_nonneg_left testB K0
  have c : S.eval d ≤ K * ((test i).invCap * (B * balance (test i) (rest i))) :=
    IsPreorder.le_trans _ _ _ here (IsPreorder.le_trans _ _ _ hi a)
  have p := OrderedRing.mul_le_mul_of_nonneg_left c (OrderedRing.mul_nonneg H0 phi0)
  have q := OrderedRing.mul_le_mul_of_nonneg_left (lower i)
    (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg K0 phi0) (Preorder.le_of_lt bp))
  rw [Semiring.mul_assoc H phi, sEq] at p
  by_cases done : H ≤ K * phi
  · exact done
  · have bad := OrderedRing.mul_lt_mul_of_pos_right (show K * phi < H by grind) bp
    grind

/-- Each recorded sweep has a nonnegative expansion at most half the
    previous expansion. Fast responses leave the list unchanged. -/
def Halves (R : Type) [CommRing R] [LE R] : List R → R → Prop
  | [], _ => True
  | h :: rest, H => 0 ≤ h ∧ 2 * h ≤ H ∧ Halves R rest h

def lastExpansion : List R → R → R
  | [], H => H
  | h :: rest, _ => lastExpansion rest h

omit [DecidableLE R] in
theorem scale_after (improvements : List R) {H : R} (run : Halves R improvements H) :
    (2:R)^improvements.length * lastExpansion improvements H ≤ H := by
  induction improvements generalizing H with
  | nil => rw [List.length_nil, Semiring.pow_zero, Semiring.one_mul, lastExpansion]; exact le_refl _
  | cons h rest ih =>
    have le := ih (H := h) run.2.2
    have halve := run.2.1
    rw [List.length_cons, Semiring.pow_succ, lastExpansion]
    grind

omit [DecidableLE R] in
theorem scale_mono (improvements : List R) {H : R} (run : Halves R improvements H) :
    ∀ h, h ∈ H :: improvements → lastExpansion improvements H ≤ h := by
  induction improvements generalizing H with
  | nil =>
    intro h hh
    have e := List.mem_singleton.mp hh
    rw [e, lastExpansion]
    exact le_refl _
  | cons h rest ih =>
    have mid := ih (H := h) run.2.2
    intro x hx
    rw [lastExpansion]
    rcases List.mem_cons.mp hx with (rfl | mem)
    · have last := mid h (List.mem_cons_self ..)
      have nn := run.1
      have half := run.2.1
      grind
    · exact mid _ mem

omit [DecidableLE R] in
/-- With the improved initial bound, the number of sweep improvements
    satisfies 2^r ≤ K on a positive-optimum instance. -/
theorem sweep_count (improvements : List R) {H K opt : R}
    (run : Halves R improvements H)
    (upper : H ≤ K * opt) (lower : opt ≤ lastExpansion improvements H)
    (pos : 0 < opt) : (2:R)^improvements.length ≤ K := by
  have nn : ∀ n : Nat, 0 ≤ (2:R)^n := by
    intro n
    induction n with
    | zero => rw [Semiring.pow_zero]; exact OrderedRing.zero_le_one
    | succ n ih =>
      rw [Semiring.pow_succ]
      exact OrderedRing.mul_nonneg ih (by grind)
  have h := OrderedRing.mul_le_mul_of_nonneg_left lower (nn improvements.length)
  have le := scale_after improvements run
  by_cases done : (2:R)^improvements.length ≤ K
  · exact done
  · have bad := OrderedRing.mul_lt_mul_of_pos_right (LinearOrder.lt_of_not_le done) pos
    exact False.elim (Preorder.not_ge_of_lt bad
      (IsPreorder.le_trans _ _ _ h (IsPreorder.le_trans _ _ _ le upper)))

/-- A fixed edge has the same value c·H = 2A·u at all scales. Thus the
    final normalized capacity dominates the capacity in any earlier round.
    This is the comparison required by (8). -/
theorem reuse_current (improvements : List R) {H old cOld cFinal load j : R}
    (run : Halves R improvements H) (atRound : old ∈ H :: improvements)
    (sameEdge : cOld * old = cFinal * lastExpansion improvements H)
    (positive : 0 < lastExpansion improvements H) (capacity : 0 ≤ cOld)
    (nonneg : 0 ≤ load) (edge : mag j ≤ cOld * load) :
    mag j ≤ cFinal * load := by
  have le := OrderedRing.mul_le_mul_of_nonneg_left
    (scale_mono improvements run old atRound) capacity
  have c : cOld ≤ cFinal := by
    by_cases good : cOld ≤ cFinal
    · exact good
    · have bad := OrderedRing.mul_lt_mul_of_pos_right (show cFinal < cOld by grind) positive
      grind
  exact IsPreorder.le_trans _ _ _ edge (OrderedRing.mul_le_mul_of_nonneg_right c nonneg)

/-- The test cut's inverse capacity is at the final scale. A zero-sum
    vector with coordinates of magnitude at most one then causes at most
    unit normalized imbalance, using H₀ ≤ φ(U) and s_final ≤ H₀. -/
theorem test_net (vs : List V) (U : Cut V R) (rest : List V)
    (part : vs.Perm (U.side ++ rest)) (pos : 0 ≤ U.invCap)
    {H s originalInv : R} (scaled : U.invCap = s * originalInv)
    (earlier : s ≤ H) (num : 0 ≤ originalInv) (lower : H * originalInv * balance U rest ≤ 1)
    {d : V → R} (zero : total vs d = 0) (bound : ∀ v, mag (d v) ≤ 1) :
    mag (U.eval d) ≤ 1 := by
  have nn (xs : List V) : 0 ≤ count R xs := by
    have h := total_mono xs (fun _ => OrderedRing.zero_le_one (R := R))
    rw [total_zero xs _ (fun _ => rfl)] at h
    exact h
  have bpos : 0 ≤ balance U rest := by
    unfold balance smaller
    split <;> exact nn _
  have le := OrderedRing.mul_le_mul_of_nonneg_right
    (OrderedRing.mul_le_mul_of_nonneg_right earlier num) bpos
  have raw := test_bound vs U rest part pos zero bound
  rw [scaled, Semiring.one_mul] at raw
  exact IsPreorder.le_trans _ _ _ raw (IsPreorder.le_trans _ _ _ le lower)

end UniformCut.Initial

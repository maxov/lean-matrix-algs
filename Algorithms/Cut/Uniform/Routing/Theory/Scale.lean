/- Scaling all capacities preserves the quality of the cuts. -/
import Algorithms.Cut.Uniform.Routing.Theory.Oracle
import Algorithms.Cut.Uniform.Weights.Theory.Adaptive
import Algorithms.Cut.Uniform.Cut.Theory.Start
import Algorithms.Cut.Uniform.Trials.Theory.Search
namespace UniformCut.Scale
open Std Lean.Grind CutCertificate Sides
variable {V E I T R : Type} [Field R]
def liftCut (s : R) (U : Cut V R) : Cut V R := ⟨U.side, s * U.invCap⟩
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

theorem lift_cover {vs : List V} {target : Cut V R} {test : I → Cut V R} {K s : R}
    (h : Covers vs target test K) (hs : 0 < s) :
    Covers vs (liftCut s target) (fun i => liftCut s (test i)) K := by
  intro d zero
  obtain ⟨i, hi⟩ := h d zero
  have eq (U : Cut V R) : mag ((liftCut s U).eval d) = s * mag (U.eval d) := by
    have a : (liftCut s U).eval d = s * U.eval d := Semiring.mul_assoc _ _ _
    rw [a, Current.mag_mul, show mag s = s by unfold mag; split <;> grind]
  refine ⟨i, ?_⟩
  rw [eq, eq]
  have := OrderedRing.mul_le_mul_of_nonneg_left hi (Preorder.le_of_lt hs)
  grind

variable [DecidableEq V] {vs : List V} {es : List E} {src dst : E → V}
  {u c : E → R} {s H A : R}

theorem normal (g : Graph vs es src dst) (conn : Network.Connected es src dst)
    (hu : ∀ e, 0 < u e) (hs : 0 < s) (scaled : ∀ e, s * c e = u e)
    (S : Side R vs) :
    Current.Normal es c src dst (liftCut s (Start.cut vs es u src dst S)) := by
  have cp := cost_pos g conn hu S
  refine ⟨S.property.1, Preorder.le_of_lt (OrderedRing.mul_pos hs
    (Field.IsOrdered.inv_pos_iff.mpr cp)), ?_⟩
  change s * (cost es u src dst S.val)⁻¹ * cost es c src dst S.val = 1
  have eq := cost_scale es src dst S.val (u := u) (B := (1:R)) (fun e =>
    (scaled e).trans (Semiring.one_mul _).symm)
  rw [Semiring.one_mul] at eq
  rw [CommRing.mul_comm s _, Semiring.mul_assoc, eq, Field.inv_mul_cancel (Preorder.ne_of_gt cp)]

theorem large_test {S : Side R vs} (hs : 0 < s)
    (scaled : ∀ e, s * c e = u e) (le : s ≤ value vs es u src dst S) :
    count R S.val ≤ cost es c src dst S.val ∨
    count R vs - count R S.val ≤ cost es c src dst S.val := by
  have b := OrderedRing.mul_le_mul_of_nonneg_right le (Preorder.le_of_lt S.property.2)
  rw [value_mul] at b
  have eq := cost_scale es src dst S.val (u := u) (B := (1:R)) (fun e =>
    (scaled e).trans (Semiring.one_mul _).symm)
  rw [Semiring.one_mul] at eq
  rw [← eq] at b
  have fin := (Field.IsOrdered.mul_le_mul_iff_of_pos_left hs).mp b
  unfold bal at fin
  split at fin
  · exact .inl fin
  · exact .inr fin

variable [DecidableEq E] [DecidableEq T]

/-- Resource inequalities and lists used for the decision at a fixed scale.
    The order of ts is time order. Left tests are edges, right tests are cuts. -/
structure Schedule (vs : List V) (es : List E) (ts : List T)
    (js : List (E ⊕ I)) (K : R) (L : R → R) (base : E → R) (k : Nat) : Prop where
  nd : ts.Nodup
  allT : ∀ t, t ∈ ts
  nonempty : js ≠ []
  allJ : ∀ j, j ∈ js
  rounds : 0 < total ts (fun _ => (1:R))
  enough : K*K * L (total js (fun _ => (1:R))) ≤ total ts (fun _ => (1:R))
  bp : ∀ e, 0 < base e
  bu : total es base = 1
  iters : total vs (fun _ => (1:R)) ≤ (2:R)^(2^k:Nat)

/-- A stopping certificate is a history of fast responses, independent of
    the competitor S. Estimated load data may differ from the true loads. -/
def Completed (vs : List V) (es : List E) (src dst : E → V) (ts : List T)
    (js : List (E ⊕ I)) (K ell : R) (L : R → R) (base c : E → R)
    (test : I → Cut V R) : Prop :=
  ∃ (p : T → E ⊕ I → R) (lam load r : T → E → R) (walk : T → Walk V E R),
    Game.Run ts es js K L (Game.tests test (Current.shares c src dst)) p base lam load r ∧
    (∀ t e, (walk t).c e ≤ c e) ∧
    (∀ t, Valid vs es src dst ell (lam t) (load t) (walk t)) ∧
    (∀ t, Slow.Gap vs (Voltages.applyP vs (walk t).P))

variable {ts : List T} {js : List (E ⊕ I)} {K ell : R} {L : R → R} {base : E → R} {k : Nat}

/-- Run from fresh prices at this scale. This variant is sufficient for
    existence. The certificate also covers retained histories across scales. -/
theorem decide_scale (g : Graph vs es src dst) (par : Parameters vs A ell L)
    (conn : Network.Connected es src dst)
    (incident : ∀ i, ∃ e, e ∈ es ∧ (src e = i ∨ dst e = i))
    (sch : Schedule vs es ts js K L base k)
    (hK : 1 ≤ K) (hc : ∀ e, 0 < c e)
    (test : I → Cut V R) (si : ∀ i, Current.Normal es c src dst (test i)) :
    Slow.Found vs es src dst c A ∨ Completed vs es src dst ts js K ell L base c test := by
  have pos := fun e => Preorder.le_of_lt (hc e)
  let share := Current.shares c src dst
  let q := Game.tests test share
  have law := fun i => Current.concrete_law es (test i) c src dst pos (si i)
  have qp : ∀ j e, 0 ≤ q j e := by
    intro j e
    cases j with
    | inl a => simp only [q, Game.tests]; split <;> grind
    | inr i => exact (law i).nonneg e
  have qu : ∀ j, total es (q j) = 1 := by
    intro j
    cases j with
    | inl a =>
      have h := Game.point es (fun _ => (1:R)) a g.ndE
      simpa only [q, Game.tests, Semiring.mul_one, ite_eq_left (g.allE a)] using h
    | inr i => exact (law i).unit
  rcases Adaptive.run vs es src dst c A ell K L ts js q base hK sch.nd sch.allT
      sch.nonempty sch.allJ sch.rounds sch.enough sch.bp sch.bu qp qu
      (oracle g par conn incident k sch.iters c hc) with found | ⟨p,lam,l,walk,game,same,legal,gaps⟩
  · exact .inl found
  · exact .inr ⟨p,lam,l,l,walk,game,fun t e => by rw [same t]; exact le_refl _, legal,gaps⟩

/-- A checkable relation between the incumbent and a better threshold cut. -/
def Improves (vs : List V) (es : List E) (src dst : E → V)
    (u : E → R) (A : R) (X Y : Side R vs) : Prop :=
  ∃ (c : E → R) (t : V → R) (b : Bool) (r : R),
    (∀ e, value vs es u src dst X * c e = 2 * A * u e) ∧ 0 ≤ r ∧
    Y.val = selected vs b t r ∧ Sweep.Good vs es src dst c A (Sweep.side b t r)

/-- The decision to stop is justified solely by the run and its scale. -/
def Stops (vs : List V) (es : List E) (src dst : E → V) (ts : List T)
    (js : List (E ⊕ I)) (K A ell : R) (L : R → R) (base u : E → R)
    (test : I → Side R vs) (X : Side R vs) : Prop :=
  ∃ (s : R) (c : E → R), 0 < s ∧ (∀ e, s * c e = u e) ∧
    2 * A * s = value vs es u src dst X ∧
    Completed vs es src dst ts js K ell L base c
      (fun i => liftCut s (Start.cut vs es u src dst (test i)))

/-- Glue the fixed-scale decision to a scale search. Every accepting
    transcript gives a lower bound simultaneously for all competing cuts. -/
theorem search_oracle (g : Graph vs es src dst) (par : Parameters vs A ell L)
    (conn : Network.Connected es src dst)
    (incident : ∀ i, ∃ e, e ∈ es ∧ (src e = i ∨ dst e = i))
    (sch : Schedule vs es ts js K L base k) (hK : 1 ≤ K)
    (hu : ∀ e, 0 < u e) (ha : 1 ≤ 2*A)
    (test : I → Side R vs) (init : Side R vs)
    (best : ∀ i, value vs es u src dst init ≤ value vs es u src dst (test i))
    (cover : ∀ S : Side R vs, Covers vs (Start.cut vs es u src dst S)
      (fun i => Start.cut vs es u src dst (test i)) K) :
    Search.Oracle (value vs es u src dst) init A
      (Improves vs es src dst u A) (Stops vs es src dst ts js K A ell L base u test) := by
  have values := value_pos g conn hu
  have a : 0 < 2*A := by grind
  constructor
  · intro X _
    let H := value vs es u src dst X
    let z := (2*A)⁻¹ * H
    have hz : 0 < z := OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr a) (values X)
    have eq : 2*A*z = H := by
      unfold z
      rw [← Semiring.mul_assoc, Field.mul_inv_cancel (Preorder.ne_of_gt a), Semiring.one_mul]
    let d := fun e => z⁻¹ * u e
    have hd := fun e => OrderedRing.mul_pos (Field.IsOrdered.inv_pos_iff.mpr hz) (hu e)
    have xd : ∀ e, z * d e = u e := by
      intro e
      unfold d
      rw [← Semiring.mul_assoc, Field.mul_inv_cancel (Preorder.ne_of_gt hz), Semiring.one_mul]
    rcases decide_scale g par conn incident sch hK hd
        (fun i => liftCut z (Start.cut vs es u src dst (test i)))
        (fun i => normal g conn hu hz xd (test i)) with found | done
    · obtain ⟨f,m,b,r,hr,good⟩ := found
      obtain ⟨Y, sel, _⟩ := good_side g b (fun i => f i - m) r good
      refine .inl ⟨Y, d, (fun i => f i - m), b, r, ?_, hr, sel, good⟩
      intro e
      change H * d e = _
      rw [← eq, Semiring.mul_assoc (2*A), xd]
    · exact .inr ⟨z, d, hz, xd, eq, done⟩
  · intro X Y _ step
    obtain ⟨d,t,b,r,eq,_,sel,good⟩ := step
    obtain ⟨Z, sz, cheap⟩ := good_side g b t r good
    have yz : Y = Z := Subtype.ext (sel.trans sz.symm)
    rw [yz]
    exact rescale Z (values X) par.apos eq cheap
  · intro X small stopped S
    obtain ⟨z,d,hz,xd,eq,p,lam,l,r,walk,game,reuse,legal,gaps⟩ := stopped
    have zd : ∀ e, value vs es u src dst X * d e = 2 * A * u e := by
      intro e
      rw [← eq, Semiring.mul_assoc (2*A), xd]
    have dp : ∀ e, 0 ≤ d e := by
      intro e
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hz).mp
      rw [Semiring.mul_zero, xd]
      exact Preorder.le_of_lt (hu e)
    have sz : z ≤ value vs es u src dst X := by
      have := OrderedRing.mul_le_mul_of_nonneg_right ha (Preorder.le_of_lt hz)
      rw [Semiring.one_mul, eq] at this
      exact this
    let toCut := fun Y => liftCut z (Start.cut vs es u src dst Y)
    refine approximation g par ts js (toCut S) (fun i => toCut (test i)) K _ _
      (bal R vs S.val) d base lam l r p walk hK (Preorder.le_of_lt (values S)) dp
      (normal g conn hu hz xd S) (fun i => normal g conn hu hz xd (test i))
      (lift_cover (cover S) hz) game legal reuse gaps ?_ S.property.2
      (bal_le_left R vs S.val) (bal_le_right R vs S.val) ?_
    · intro i
      exact large_test (S := test i) (src := src) (dst := dst) (es := es) hz xd
        (Std.IsPreorder.le_trans _ _ _ sz (Std.IsPreorder.le_trans _ _ _ small (best i)))
    · change value vs es u src dst X * cost es d src dst S.val =
        2*A * value vs es u src dst S * bal R vs S.val
      rw [cost_scale es src dst S.val zd, Semiring.mul_assoc (2*A), value_mul]

end UniformCut.Scale

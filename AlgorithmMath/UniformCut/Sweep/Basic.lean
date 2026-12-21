/-
  Finite coarea and median sweeps for weighted undirected graphs.
  For each positive or negative part we integrate exactly on a sorted grid
  of vertex values. Equal values contribute zero-length intervals.
-/
import AlgorithmMath.UniformCut.Cut.Certificate

namespace UniformCut.Sweep
open Std Lean.Grind CutCertificate

variable {R V E : Type} [Field R]
variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
variable [DecidableLE R]

/-- A zero-one indicator for x strictly above the threshold r. -/
def point (x r : R) : R := if x ≤ r then 0 else 1

/-- Left endpoint quadrature, exact for the step functions used here. -/
def area (a : R) (xs : List R) (f : R → R) : R :=
  match xs with
  | [] => 0
  | x :: ys => (x - a) * f a + area x ys f

def sorted (xs : List R) := xs.mergeSort (fun x y => decide (x ≤ y))

omit [Field R] [LT R] [LawfulOrderLT R] [OrderedRing R] in
theorem sorted_pw (xs : List R) : (sorted xs).Pairwise (· ≤ ·) := by
  have h := List.pairwise_mergeSort (le := fun x y : R => decide (x ≤ y))
    (by intro x y z h g; simp only [decide_eq_true_eq] at *; exact IsPreorder.le_trans x y z h g)
    (by intro x y; simp; exact IsLinearPreorder.le_total x y) xs
  simpa [sorted] using h

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem area_sub (xs : List R) (a : R) (f g : R → R) :
    area a xs (fun r => f r - g r) = area a xs f - area a xs g := by
  induction xs generalizing a with
  | nil => simp only [area]; grind
  | cons x xs ih => simp only [area, ih]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem area_scale (xs : List R) (a b : R) (f : R → R) :
    area a xs (fun r => b * f r) = b * area a xs f := by
  induction xs generalizing a with
  | nil => simp only [area]; grind
  | cons x xs ih => simp only [area, ih]; grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem area_total (xs : List R) (a : R) (ys : List V) (f : V → R → R) :
    area a xs (fun r => total ys (fun y => f y r)) =
      total ys (fun y => area a xs (f y)) := by
  induction xs generalizing a with
  | nil => exact (total_zero ys _ (fun _ => rfl)).symm
  | cons x xs ih => simp only [area, ih, total_add, total_scale]

/-- General telescoping identity. We only require a breakpoint at x when x>a. -/
theorem area_point_aux (a : R) (xs : List R) (x : R)
    (ordered : (a :: xs).Pairwise (· ≤ ·)) (mem : a < x → x ∈ xs) :
    area a xs (point x) = if x ≤ a then 0 else x - a := by
  induction xs generalizing a with
  | nil =>
    have h : x ≤ a := by simp at mem; grind
    rw [area, ite_eq_left h]
  | cons b xs ih =>
    have ab := (List.pairwise_cons.mp ordered).1 b (by simp)
    have ih' := ih b (List.pairwise_cons.mp ordered).2 (by
      intro h
      have m := mem (by grind)
      simp only [List.mem_cons] at m
      grind)
    rw [area, ih']
    unfold point
    split
    next h => rw [ite_eq_left (show x ≤ b by grind)]; grind
    next h =>
      split
      next h' =>
        have hb := mem (by grind)
        have hx : x = b := by
          rcases List.mem_cons.mp hb with e | e
          · exact e
          · have := (List.pairwise_cons.mp (List.pairwise_cons.mp ordered).2).1 x e
            grind
        grind
      next => grind

theorem area_point (xs : List R) (x : R)
    (pos : ∀ y, y ∈ xs → 0 ≤ y) (mem : x ∈ xs) :
    area 0 (sorted xs) (point x) = x := by
  have px := pos x mem
  have h : (0 :: sorted xs).Pairwise (· ≤ ·) :=
    List.pairwise_cons.mpr ⟨fun y hy => pos y (List.mem_mergeSort.mp hy), sorted_pw xs⟩
  rw [area_point_aux 0 (sorted xs) x h (fun _ => List.mem_mergeSort.mpr mem)]
  split <;> grind

theorem point_mono {x y : R} (h : x ≤ y) (r : R) : point x r ≤ point y r := by
  unfold point
  split <;> split <;> grind

/-- Edge version of coarea. -/
theorem area_cross (xs : List R) (x y : R)
    (pos : ∀ z, z ∈ xs → 0 ≤ z) (mx : x ∈ xs) (my : y ∈ xs) :
    area 0 (sorted xs) (fun r => mag (point x r - point y r)) = mag (x - y) := by
  by_cases h : x ≤ y
  · have h' : (fun r => mag (point x r - point y r)) =
        (fun r => point y r - point x r) := by
      funext r
      have := point_mono h r
      unfold mag
      split <;> grind
    rw [h', area_sub, area_point xs y pos my, area_point xs x pos mx]
    unfold mag
    split <;> grind
  · have h' : (fun r => mag (point x r - point y r)) =
        (fun r => point x r - point y r) := by
      funext r
      have := point_mono (show y ≤ x by grind) r
      unfold mag
      split <;> grind
    rw [h', area_sub, area_point xs x pos mx, area_point xs y pos my]
    unfold mag
    split <;> grind

/-- The size and cost statements hold separately for each squared half. -/
theorem coarea (vs : List V) (es : List E) (src dst : E → V) (c : E → R) (f : V → R)
    (allV : ∀ v, v ∈ vs) (pos : ∀ v, 0 ≤ f v) :
    let xs := sorted (vs.map f)
    area 0 xs (fun r => total vs (fun v => point (f v) r)) = total vs f ∧
    area 0 xs (fun r => total es (fun e => c e *
        mag (point (f (src e)) r - point (f (dst e)) r))) =
      total es (fun e => c e * mag (f (src e) - f (dst e))) := by
  have mem : ∀ v, f v ∈ vs.map f := fun v => List.mem_map.mpr ⟨v, allV v, rfl⟩
  have nonneg : ∀ x, x ∈ vs.map f → 0 ≤ x := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
    exact pos v
  constructor
  · rw [area_total _ _ vs (fun v r => point (f v) r)]
    have h := fun v => area_point _ (f v) nonneg (mem v)
    simp only [h]
  · rw [area_total _ _ es (fun e r => c e *
        mag (point (f (src e)) r - point (f (dst e)) r))]
    have h := fun i j => area_cross _ (f i) (f j) nonneg (mem i) (mem j)
    simp only [area_scale, h]

omit [DecidableLE R] in
private theorem expensive (xs : List R) (a A : R) (f g : R → R)
    (ordered : (a :: xs).Pairwise (· ≤ ·)) (base : 0 ≤ a)
    (posf : ∀ r, 0 ≤ f r) (posg : ∀ r, 0 ≤ g r)
    (bad : ∀ r, 0 ≤ r → 0 < f r → A * f r < g r) :
    (area a xs f = 0 ∧ 0 ≤ area a xs g) ∨ A * area a xs f < area a xs g := by
  induction xs generalizing a with
  | nil => simp only [area]; grind
  | cons b xs ih =>
    have ab := (List.pairwise_cons.mp ordered).1 b (by simp)
    have ih' := ih b (List.pairwise_cons.mp ordered).2 (by grind)
    have h : ((b-a) * f a = 0 ∧ 0 ≤ (b-a) * g a) ∨ A * ((b-a) * f a) < (b-a) * g a := by
      have pf := posf a
      have pg := OrderedRing.mul_nonneg (show 0 ≤ b-a by grind) (posg a)
      by_cases p : a < b ∧ 0 < f a
      · have := OrderedRing.mul_lt_mul_of_pos_left (bad a base p.2) (show 0 < b-a by grind)
        right
        grind
      · left
        have : b = a ∨ f a = 0 := by grind
        rcases this with h | h <;> rw [h] <;> grind
    simp only [area]
    rcases ih' with ⟨h₁, h₂⟩ | h₃
    · rw [h₁]
      rcases h with ⟨h₄,h₅⟩ | h₆
      · rw [h₄]; grind
      · grind
    · rcases h with ⟨h₄,h₅⟩ | h₆
      · rw [h₄]; grind
      · grind

/-- If the integrated cost is cheap, one nonempty threshold cut is cheap. -/
theorem threshold (vs : List V) (es : List E) (src dst : E → V) (c : E → R)
    (f : V → R) (A : R) (allV : ∀ v, v ∈ vs) (hc : ∀ e, 0 ≤ c e)
    (hf : ∀ v, 0 ≤ f v) (volume : 0 < total vs f)
    (bound : total es (fun e => c e * mag (f (src e) - f (dst e))) ≤ A * total vs f) :
    ∃ r : R, 0 ≤ r ∧ 0 < total vs (fun v => point (f v) r) ∧
      total es (fun e => c e * mag (point (f (src e)) r - point (f (dst e)) r)) ≤
        A * total vs (fun v => point (f v) r) := by
  let xs := sorted (vs.map f)
  let size := fun r => total vs (fun v => point (f v) r)
  let cost := fun r => total es (fun e => c e * mag (point (f (src e)) r - point (f (dst e)) r))
  have ord : (0 :: xs).Pairwise (· ≤ ·) := by
    refine List.pairwise_cons.mpr ⟨?_, sorted_pw _⟩
    intro x hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (List.mem_mergeSort.mp hx)
    exact hf v
  have sz : ∀ r, 0 ≤ size r := by
    intro r
    exact total_nonneg vs _ (fun v => by unfold point; split <;> grind)
  have cz : ∀ r, 0 ≤ cost r := by
    intro r
    apply total_nonneg
    intro e
    apply OrderedRing.mul_nonneg (hc e)
    unfold mag
    split <;> grind
  apply Classical.byContradiction
  intro contra
  have bad : ∀ r, 0 ≤ r → 0 < size r → A * size r < cost r := by
    intro r hr h
    have n : ¬ cost r ≤ A * size r := fun p => contra ⟨r,hr,h,p⟩
    grind
  have no := expensive xs 0 A size cost ord (by grind) sz cz bad
  have areas : area 0 xs size = total vs f ∧
      area 0 xs cost = total es (fun e => c e * mag (f (src e) - f (dst e))) :=
    coarea vs es src dst c f allV hf
  rw [areas.1, areas.2] at no
  grind

/-- The flag true selects the positive half and false the negative half. -/
def part (b : Bool) (x : R) : R :=
  if b then (if x ≤ 0 then 0 else x*x) else (if x ≤ 0 then x*x else 0)

def side (b : Bool) (t : V → R) (r : R) : V → R :=
  fun v => point (part b (t v)) r

def Median (vs : List V) (t : V → R) : Prop :=
  ∀ b : Bool, 2 * total vs (side b t 0) ≤ total vs (fun _ => (1:R))

def Good (vs : List V) (es : List E) (src dst : E → V) (c : E → R)
    (A : R) (x : V → R) : Prop :=
  0 < total vs x ∧ 2 * total vs x ≤ total vs (fun _ => (1:R)) ∧
    total es (fun e => c e * mag (x (src e) - x (dst e))) ≤ A * total vs x

theorem part_nonneg (b : Bool) (x : R) : 0 ≤ part b x := by
  have := OrderedRing.sq_nonneg (a := x)
  cases b <;> simp only [part, ↓reduceIte, Bool.false_eq_true] <;> split <;> grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem part_total (x : R) : part true x + part false x = x*x := by
  simp only [part, ↓reduceIte, Bool.false_eq_true]
  split <;> grind

theorem edge (x y : R) :
    mag (part true x - part true y) + mag (part false x - part false y) ≤
      mag (x-y) * (mag x + mag y) := by
  have sx := OrderedRing.sq_nonneg (a := x)
  have sy := OrderedRing.sq_nonneg (a := y)
  by_cases hx : x ≤ 0 <;> by_cases hy : y ≤ 0
  · simp only [part, mag, Bool.false_eq_true, ↓reduceIte, hx, hy]
    by_cases h : x-y ≤ 0
    · have pr := OrderedRing.mul_nonneg_of_nonpos_of_nonpos h (show x+y ≤ 0 by grind)
      rw [ite_eq_left h]
      split <;> split <;> grind
    · have pr := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x-y by grind)
        (show x+y ≤ 0 by grind)
      rw [ite_eq_right h]
      split <;> split <;> grind
  · have pr := OrderedRing.mul_nonpos_of_nonpos_of_nonneg hx (show 0 ≤ y by grind)
    simp only [part, mag, Bool.false_eq_true, ↓reduceIte, hx, hy]
    rw [ite_eq_left (show x-y ≤ 0 by grind)]
    split <;> split <;> grind
  · have pr := OrderedRing.mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x by grind) hy
    simp only [part, mag, Bool.false_eq_true, ↓reduceIte, hx, hy]
    rw [ite_eq_right (show ¬x-y ≤ 0 by grind)]
    split <;> split <;> grind
  · simp only [part, mag, Bool.false_eq_true, ↓reduceIte, hx, hy]
    by_cases h : x-y ≤ 0
    · have pr := OrderedRing.mul_nonpos_of_nonpos_of_nonneg h (show 0 ≤ x+y by grind)
      rw [ite_eq_left h]
      split <;> split <;> grind
    · have pr := OrderedRing.mul_nonneg (show 0 ≤ x-y by grind) (show 0 ≤ x+y by grind)
      rw [ite_eq_right h]
      split <;> split <;> grind

theorem cheap (vs : List V) (es : List E) (src dst : E → V) (c : E → R) (t : V → R)
    (A : R) (allV : ∀ v, v ∈ vs) (hc : ∀ e, 0 ≤ c e) (med : Median vs t)
    (nonzero : 0 < total vs (fun v => t v * t v))
    (h : total es (fun e => c e * mag (t (src e) - t (dst e)) *
      (mag (t (src e)) + mag (t (dst e)))) ≤ A * total vs (fun v => t v * t v)) :
    ∃ b : Bool, ∃ r : R, 0 ≤ r ∧ Good vs es src dst c A (side b t r) := by
  let vol := fun b => total vs (fun v => part b (t v))
  let cost := fun b => total es (fun e =>
    c e * mag (part b (t (src e)) - part b (t (dst e))))
  have vnn : ∀ b, 0 ≤ vol b := fun b => total_nonneg vs _ (fun v => part_nonneg b (t v))
  have cnn : ∀ b, 0 ≤ cost b := by
    intro b
    apply total_nonneg
    intro e
    apply OrderedRing.mul_nonneg (hc e)
    unfold mag
    split <;> grind
  have v : vol true + vol false = total vs (fun v => t v * t v) := by
    unfold vol
    rw [← total_add]
    simp only [part_total]
  have bound : cost true + cost false ≤ A * (vol true + vol false) := by
    rw [v]
    refine IsPreorder.le_trans _ _ _ ?_ h
    unfold cost
    rw [← total_add]
    apply total_mono
    intro e
    have hmul := OrderedRing.mul_le_mul_of_nonneg_left (edge (t (src e)) (t (dst e))) (hc e)
    grind
  have choose : ∃ b, 0 < vol b ∧ cost b ≤ A * vol b := by
    have z := vnn true
    have z' := vnn false
    have p := cnn true
    have p' := cnn false
    by_cases ok : 0 < vol true ∧ cost true ≤ A * vol true
    · exact ⟨true,ok⟩
    · refine ⟨false, ?_⟩
      by_cases zero : vol true = 0
      · rw [zero] at bound
        grind
      · by_cases zero' : vol false = 0
        · rw [zero'] at bound
          grind
        · grind
  obtain ⟨b,vb,cb⟩ := choose
  obtain ⟨r,hr,sz,bnd⟩ := threshold vs es src dst c (fun v => part b (t v)) A allV hc
    (fun v => part_nonneg b (t v)) vb cb
  refine ⟨b,r,hr,sz,?_,bnd⟩
  have sub : total vs (side b t r) ≤ total vs (side b t 0) := by
    apply total_mono
    intro u
    unfold side point
    split <;> split <;> grind
  have := med b
  grind

section MedianExists

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
private theorem total_zero_mem (xs : List V) (f : V → R) (h : ∀ v, v ∈ xs → f v = 0) :
    total xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [total,h x (by simp),ih (fun v hv => h v (by simp [hv]))]
    grind

omit [DecidableLE R] in
private theorem count_le (xs ys : List V) (h : xs.length ≤ ys.length) :
    total xs (fun _ => (1:R)) ≤ total ys (fun _ => (1:R)) := by
  induction xs generalizing ys with
  | nil => exact total_nonneg ys _ (fun _ => OrderedRing.zero_le_one)
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons] at h
      exact OrderedAdd.add_le_add (show (1:R) ≤ 1 by grind) (ih ys (by omega))

omit [DecidableLE R] in
private theorem half (xs ys : List R) (h : 2*xs.length ≤ ys.length)
    (g : R → R) (hg : ∀ x, g x ≤ 1) :
    2 * total xs g ≤ total ys (fun _ => (1:R)) := by
  have aux := count_le (R:=R) (xs ++ xs) ys (by rw [List.length_append]; omega)
  rw [total_append] at aux
  have := total_mono xs hg
  grind

private theorem median_part (l r : List R) (m : R)
    (lo : ∀ x, x ∈ l → x ≤ m) (hi : ∀ x, x ∈ r → m ≤ x)
    (ls : 2*l.length ≤ (l ++ m :: r).length)
    (rs : 2*r.length ≤ (l ++ m :: r).length) (b : Bool) :
    2 * total (l ++ m :: r) (fun x => point (part b (x-m)) 0) ≤
    total (l ++ m :: r) (fun _ => (1:R)) := by
  let g := fun x => point (part b (x-m)) 0
  have le : ∀ x, g x ≤ 1 := fun x => by unfold g point; split <;> grind
  have zm : g m = 0 := by
    unfold g point part
    rw [show m-m = 0 by grind]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind
  change 2 * total (l ++ m :: r) g ≤ _
  rw [total_append l (m::r) g,total,zm]
  cases b with
  | false =>
    have z : total r g = 0 := by
      apply total_zero_mem
      intro x h
      have := hi x h
      simp only [g, point, part, Bool.false_eq_true, ↓reduceIte]
      by_cases p : x - m ≤ 0
      · have e : x - m = 0 := by grind
        rw [ite_eq_left p, e]
        split <;> grind
      · rw [ite_eq_right p]
        split <;> grind
    have := half _ _ ls g le
    grind
  | true =>
    have z : total l g = 0 := by
      apply total_zero_mem
      intro x h
      have := lo x h
      simp only [g, point, part, ↓reduceIte]
      rw [ite_eq_left (show x-m ≤ 0 by grind)]
      split <;> grind
    have := half _ _ rs g le
    grind

/-- The upper median of a sorted list, with zero for the empty list. -/
def middle (xs : List R) : R :=
  if h : xs.length / 2 < xs.length then xs[xs.length / 2] else 0

/-- Both strict sides of the chosen median have at most half the vertices, even with ties. -/
theorem middle_ok (vs : List V) (f : V → R) :
    Median vs (fun v => f v - middle (sorted (vs.map f))) := by
  let xs := sorted (vs.map f)
  have lift : ∀ (g : R → R), total vs (fun v => g (f v)) = total xs g := by
    intro g
    rw [← total_map]
    exact (total_perm (List.mergeSort_perm _ _) g).symm
  by_cases empty : xs = []
  · intro b
    unfold side
    rw [lift (fun x => point (part b (x-middle xs)) 0), lift (fun _ => (1:R)), empty]
    simp only [total]
    grind
  · let i := xs.length / 2
    have hlen : 0 < xs.length := by cases hxs : xs <;> simp_all
    have ix : i < xs.length := by unfold i; omega
    let l := xs.take i
    let r := xs.drop (i+1)
    let m := xs[i]
    have eq : l ++ m :: r = xs := by
      rw [← List.take_append_drop i xs]
      exact congrArg (fun ys => l ++ ys) (List.drop_eq_getElem_cons ix).symm
    have pw : (l ++ m :: r).Pairwise (· ≤ ·) := eq.symm ▸ sorted_pw (vs.map f)
    have splitpw := List.pairwise_append.mp pw
    have lo : ∀ x, x ∈ l → x ≤ m := fun x hx => splitpw.2.2 x hx m (by simp)
    have hi := (List.pairwise_cons.mp splitpw.2.1).1
    have ls : 2*l.length ≤ (l ++ m :: r).length := by
      rw [eq]
      unfold l i
      rw [List.length_take]
      omega
    have rs : 2*r.length ≤ (l ++ m :: r).length := by
      rw [eq]
      unfold r i
      rw [List.length_drop]
      omega
    have hm : middle xs = m := dite_eq_left ix
    change Median vs (fun v => f v - middle xs)
    rw [hm]
    intro b
    unfold side
    rw [lift (fun x => point (part b (x-m)) 0), lift (fun _ => (1:R)), ← eq]
    exact median_part l r m lo hi ls rs b

theorem median (vs : List V) (f : V → R) : ∃ m : R, Median vs (fun v => f v - m) :=
  ⟨_, middle_ok vs f⟩

end MedianExists

/-- Rounding a threshold down to the largest grid value at or below it
    preserves the cut. Zero is included as a possible lower endpoint. -/
private theorem round_down (xs : List R) (r : R) (hr : 0 ≤ r) :
    ∃ s, s ∈ (0 :: xs) ∧ 0 ≤ s ∧ s ≤ r ∧ ∀ x, x ∈ xs → x ≤ r → x ≤ s := by
  induction xs with
  | nil => exact ⟨0, by simp, by grind, hr, by simp⟩
  | cons a xs ih =>
    obtain ⟨s,sm,sh,sr,sub⟩ := ih
    by_cases h : s ≤ a ∧ a ≤ r
    · refine ⟨a,by simp,by grind,h.2,?_⟩
      intro x hx hxr
      rcases List.mem_cons.mp hx with rfl | e
      · grind
      · have := sub x e hxr
        grind
    · refine ⟨s,?_,sh,sr,?_⟩
      · simp only [List.mem_cons] at sm ⊢
        exact sm.imp_right Or.inr
      intro x hx hxr
      rcases List.mem_cons.mp hx with rfl | e
      · grind
      · exact sub x e hxr

/-- There are at most n+1 candidate thresholds per sign.
    No continuum search is needed to use the existential sweep lemma. -/
theorem finite_grid (vs : List V) (t : V → R) (allV : ∀ v, v ∈ vs)
    (b : Bool) (r : R) (hr : 0 ≤ r) :
    ∃ s, s ∈ (0 :: vs.map (fun v => part b (t v))) ∧ 0 ≤ s ∧ side b t s = side b t r := by
  obtain ⟨s,sm,sh,sr,sub⟩ := round_down (vs.map (fun v => part b (t v))) r hr
  refine ⟨s,sm,sh,?_⟩
  funext v
  have := sub (part b (t v)) (List.mem_map.mpr ⟨v,allV v,rfl⟩)
  unfold side point
  split <;> split <;> grind

end UniformCut.Sweep

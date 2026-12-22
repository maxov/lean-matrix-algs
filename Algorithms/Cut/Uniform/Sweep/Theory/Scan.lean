/-
Sorted sweep using one vertex event and two signed events per undirected edge.
The threshold is checked only at the beginning of a block of equal keys.
Consequently there is no candidate between the endpoints of a zero-width
edge event, even if the sorting algorithm interleaves all ties arbitrarily.
-/
import Algorithms.Cut.Uniform.Analysis.Theory.Final

noncomputable section
namespace UniformCut.SweepScan
open CutCertificate Sides

structure Event where
  key : ℝ
  size : ℝ
  cost : ℝ

variable {V E : Type}

def events (vs : List V) (es : List E) (src dst : E → V)
    (c : E → ℝ) (f : V → ℝ) : List Event :=
  ⟨0,0,0⟩ :: (vs.map (fun v => ⟨f v,1,0⟩)) ++
    es.flatMap (fun e =>
      [⟨max (f (src e)) (f (dst e)),0,c e⟩,
       ⟨min (f (src e)) (f (dst e)),0,-c e⟩])

theorem event_count (vs : List V) (es : List E) (src dst : E → V)
    (c : E → ℝ) (f : V → ℝ) :
    (events vs es src dst c f).length = vs.length + 2 * es.length + 1 := by
  have aux (xs : List E) (g : E → List Event) (h : ∀ e, (g e).length = 2) :
      (xs.flatMap g).length = 2 * xs.length := by
    induction xs with
    | nil => simp
    | cons e xs ih => rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons]; omega
  simp only [events,List.length_cons,List.length_append,List.length_map]
  rw [aux es _ (by intro; rfl)]
  omega

def above (col : Event → ℝ) (r : ℝ) (x : Event) := if r < x.key then col x else 0

private theorem per_edge (x y c r : ℝ) :
    (if r < max x y then c else 0) + (if r < min x y then -c else 0) =
      c * mag (Sweep.point x r - Sweep.point y r) := by
  simp only [lt_max_iff, lt_min_iff, Sweep.point, mag]
  by_cases hx : x ≤ r <;> by_cases hy : y ≤ r <;>
    simp [hx, hy, not_lt_of_ge, lt_of_not_ge]

theorem columns (vs : List V) (es : List E) (src dst : E → V)
    (c : E → ℝ) (f : V → ℝ) (r : ℝ) :
    total (events vs es src dst c f) (above Event.size r) =
      total vs (fun v => Sweep.point (f v) r) ∧
    total (events vs es src dst c f) (above Event.cost r) =
      total es (fun e => c e * mag (Sweep.point (f (src e)) r - Sweep.point (f (dst e)) r)) := by
  let vert (v : V) : Event := ⟨f v,1,0⟩
  let edge (e : E) : List Event :=
    [⟨max (f (src e)) (f (dst e)),0,c e⟩, ⟨min (f (src e)) (f (dst e)),0,-c e⟩]
  have vertices (ls : List V) :
      total (ls.map vert) (above Event.size r) = total ls (fun v => Sweep.point (f v) r) ∧
      total (ls.map vert) (above Event.cost r) = 0 := by
    induction ls with
    | nil => exact ⟨rfl,rfl⟩
    | cons v ls ih =>
      rw [List.map_cons,total,total,total,ih.1,ih.2]
      simp only [above,vert,Sweep.point]
      split_ifs <;> constructor <;> grind
  have edges (ls : List E) :
      total (ls.flatMap edge) (above Event.size r) = 0 ∧
      total (ls.flatMap edge) (above Event.cost r) =
        total ls (fun e => c e * mag (Sweep.point (f (src e)) r - Sweep.point (f (dst e)) r)) := by
    induction ls with
    | nil => exact ⟨rfl,rfl⟩
    | cons e ls ih =>
      rw [List.flatMap_cons,CutCertificate.total_append,CutCertificate.total_append,ih.1,ih.2,total]
      simp only [edge,total,above,ite_self,add_zero,per_edge,and_self]
  change total (⟨0,0,0⟩ :: vs.map vert ++ es.flatMap edge) _ = _ ∧
    total (⟨0,0,0⟩ :: vs.map vert ++ es.flatMap edge) _ = _
  simp only [List.cons_append,total,CutCertificate.total_append,(vertices vs).1,(vertices vs).2,
    (edges es).1,(edges es).2,add_zero,zero_add]
  simp [above]

/-- Count one event visit per transition. The real registers s and z
    hold the current size and boundary capacity. -/
def scan (A n : ℝ) : List Event → ℝ → ℝ → ℝ → List ℝ × ℕ
  | [], _, _, _ => ([],0)
  | x::xs, prev, s, z =>
    let q := scan A n xs x.key (s+x.size) (z+x.cost)
    (if x.key < prev ∧ 0 ≤ x.key ∧ 0 < s ∧ 2*s ≤ n ∧ z ≤ A*s
      then x.key :: q.1 else q.1, q.2+1)

theorem visits (A n : ℝ) (xs : List Event) (prev s z : ℝ) :
    (scan A n xs prev s z).2 = xs.length := by
  induction xs generalizing prev s z with
  | nil => rfl
  | cons x xs ih => simp only [scan,ih,List.length_cons]

def has (xs : List Event) (r : ℝ) := ∃ x ∈ xs, x.key = r
abbrev descending (xs : List Event) := xs.Pairwise (fun x y => y.key ≤ x.key)

private theorem below {xs : List Event} {r : ℝ} (h : ∀ y ∈ xs, y.key ≤ r) (col : Event → ℝ) :
    total xs (above col r) = 0 := by
  induction xs with
  | nil => rfl
  | cons a l ih =>
    rw [total,ih (fun y hy => h y (List.mem_cons_of_mem a hy)),add_zero]
    exact ite_eq_right (not_lt_of_ge (h a (List.mem_cons_self ..)))

theorem scan_spec (A n : ℝ) (xs : List Event) (prev s z r : ℝ) (ord : descending xs)
    (upper : ∀ y ∈ xs, y.key ≤ prev) :
    r ∈ (scan A n xs prev s z).1 ↔
      r < prev ∧ has xs r ∧ 0 ≤ r ∧
      0 < s + total xs (above Event.size r) ∧
      2*(s + total xs (above Event.size r)) ≤ n ∧
      z + total xs (above Event.cost r) ≤ A*(s + total xs (above Event.size r)) := by
  induction xs generalizing prev s z with
  | nil => simp [scan,has]
  | cons x xs ih =>
    obtain ⟨lo,ord'⟩ := List.pairwise_cons.mp ord
    have decomp : has (x::xs) r ↔ x.key = r ∨ has xs r := by simp [has]
    rw [scan]
    dsimp only
    rw [decomp]
    have first := upper x (List.mem_cons_self ..)
    have rest := ih x.key (s+x.size) (z+x.cost) ord' lo
    by_cases e : x.key = r
    · have h := below (xs:=x::xs) (r:=r) (by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | m
        · exact e.le
        · exact (lo y m).trans e.le)
      rw [h Event.size,h Event.cost,add_zero,add_zero]
      split <;> simp only [List.mem_cons,rest] <;> grind
    · by_cases lt : r < x.key
      · have eq (col : Event → ℝ) :
            total (x::xs) (above col r) = col x + total xs (above col r) := by
          rw [total, show above col r x = col x from ite_eq_left lt]
        rw [eq Event.size,eq Event.cost,← add_assoc,← add_assoc]
        split <;> simp only [List.mem_cons,rest] <;> grind
      · have no : ¬ has xs r := by
          rintro ⟨y,m,ey⟩
          have := lo y m
          grind
        split <;> simp only [List.mem_cons,rest] <;> grind

def ordered (xs : List Event) := xs.mergeSort (fun x y => decide (y.key ≤ x.key))

theorem ordered_desc (xs : List Event) : descending (ordered xs) := by
  have h := List.pairwise_mergeSort (le := fun x y : Event => decide (y.key ≤ x.key))
    (by intro x y z h g; simp only [decide_eq_true_eq] at *; exact g.trans h)
    (by intro x y; simp; exact le_total _ _) xs
  simpa [ordered,descending] using h

def top : List Event → ℝ
  | [] => 0
  | x::_ => x.key + 1

theorem upper_bound {xs : List Event} (ord : descending xs) :
    ∀ y ∈ xs, y.key < top xs := by
  cases xs with
  | nil => simp
  | cons x xs =>
    intro y hy
    rw [top]
    rcases List.mem_cons.mp hy with rfl | loc
    · linarith
    · linarith [(List.pairwise_cons.mp ord).1 y loc]

def run (vs : List V) (es : List E) (src dst : E → V)
    (c : E → ℝ) (f : V → ℝ) (A : ℝ) : List ℝ × ℕ :=
  let xs := ordered (events vs es src dst c f)
  scan A (vs.length:ℝ) xs (top xs) 0 0

theorem count (vs : List V) (es : List E) (src dst : E → V)
    (c : E → ℝ) (f : V → ℝ) (A : ℝ) :
    (run vs es src dst c f A).2 = vs.length + 2 * es.length + 1 := by
  unfold run
  rw [visits,ordered,List.length_mergeSort,event_count]

theorem specification (vs : List V) (es : List E) (src dst : E → V)
    (c : E → ℝ) (f : V → ℝ) (A r : ℝ) :
    r ∈ (run vs es src dst c f A).1 ↔
      has (events vs es src dst c f) r ∧ 0 ≤ r ∧
        Sweep.Good vs es src dst c A (fun v => Sweep.point (f v) r) := by
  let xs := events vs es src dst c f
  have ord := ordered_desc xs
  have ub := upper_bound ord
  have p : (ordered xs).Perm xs := List.mergeSort_perm _ _
  have h : has (ordered xs) r ↔ has xs r := by simp only [has,p.mem_iff]
  have lt : has xs r → r < top (ordered xs) := by
    intro m
    obtain ⟨x,hx,hxr⟩ := h.mpr m
    exact hxr ▸ ub x hx
  have cols := columns vs es src dst c f r
  unfold run
  dsimp only
  rw [scan_spec _ _ _ _ _ _ _ ord (fun y hy => (ub y hy).le),h,
    CutCertificate.total_perm p,CutCertificate.total_perm p,zero_add,zero_add]
  unfold xs at *
  rw [cols.1,cols.2,Sweep.Good,RealCut.count_list vs]
  exact ⟨fun t => t.2, fun t => ⟨lt t.1,t⟩⟩

theorem grid (vs : List V) (es : List E) (src dst : E → V)
    (c : E → ℝ) (f : V → ℝ) {r : ℝ} (mem : r ∈ (0 :: vs.map f)) :
    has (events vs es src dst c f) r := by
  rcases List.mem_cons.mp mem with e | e
  · exact ⟨⟨0,0,0⟩, by simp [events], e.symm⟩
  · obtain ⟨v,hv,h⟩ := List.mem_map.mp e
    refine ⟨⟨f v,1,0⟩,?_,h⟩
    simp only [events,List.cons_append,List.mem_cons,List.mem_append]
    exact Or.inr (.inl (List.mem_map.mpr ⟨v,hv,rfl⟩))

/-- Both one-sided lists are computed. Materialize the selected vertices
    only after extracting a threshold. -/
def candidates (vs : List V) (es : List E) (src dst : E → V)
    (c : E → ℝ) (A : ℝ) (t : V → ℝ) : List (Bool × ℝ) :=
  let one := fun b => ((run vs es src dst c (fun v => Sweep.part b (t v)) A).1).map
    (fun r => (b,r))
  one true ++ one false

theorem sound {vs : List V} {es : List E} {src dst : E → V}
    {c : E → ℝ} {A : ℝ} {t : V → ℝ} {b : Bool} {r : ℝ}
    (m : (b,r) ∈ candidates vs es src dst c A t) :
    0 ≤ r ∧ Sweep.Good vs es src dst c A (Sweep.side b t r) := by
  have h : r ∈ (run vs es src dst c (fun v => Sweep.part b (t v)) A).1 := by
    cases b <;> simpa [candidates] using m
  exact ((specification _ _ _ _ _ _ _ _).mp h).2

theorem complete {vs : List V} {es : List E} {src dst : E → V}
    {c : E → ℝ} {A : ℝ} {t : V → ℝ} {b : Bool} {r : ℝ}
    (allV : ∀ v, v ∈ vs) (hr : 0 ≤ r) (good : Sweep.Good vs es src dst c A (Sweep.side b t r)) :
    ∃ s, (b,s) ∈ candidates vs es src dst c A t ∧ Sweep.side b t s = Sweep.side b t r := by
  obtain ⟨s,mem,nn,eq⟩ := Sweep.finite_grid vs t allV b r hr
  rw [←eq] at good
  have h := (specification vs es src dst c (fun i => Sweep.part b (t i)) A s).mpr
    ⟨grid _ _ _ _ _ _ mem, nn, good⟩
  refine ⟨s,?_,eq⟩
  cases b <;> simp [candidates,h]

/-- Choose the first qualifying threshold, using the order of the event scan.
    Every such threshold satisfies the sweep rule of the persistent game. -/
theorem found_step [DecidableEq V] {vs : List V} {es : List E} {src dst : E → V}
    {x : Walk V E ℝ} {lam load : E → ℝ} {f : V → ℝ} {m : ℝ}
    (g : Graph vs es src dst) (n : 2 ≤ vs.length)
    (v : Valid vs es src dst (RealCut.ell vs) lam load x)
    (center : total vs f = 0) (nz : 0 < total vs (fun i => f i * f i))
    (med : Sweep.Median vs (fun i => f i-m))
    (low : total es (fun e => x.w e * ((f (src e)-f (dst e))*(f (src e)-f (dst e)))) ≤
      total vs (fun i => f i * f i)) :
    ∃ b r, ∃ Y : Side ℝ vs,
      (candidates vs es src dst x.c (RealCut.factor vs) (fun i => f i-m)).head? = some (b,r) ∧
      Y.val = selected vs b (fun i => f i-m) r ∧
      Persistent.SweepStep vs es src dst x (RealCut.factor vs) Y := by
  classical
  have par := (RealCut.bounds vs n).1
  obtain ⟨d,u,hu,ok⟩ := Slow.cheap_at vs es src dst x.c x.w lam x.h f x.alpha x.beta
    (RealCut.factor vs) (RealCut.ell vs) m g.allV (fun e => (v.capPos e).le) v.incidence
    v.ratePos v.occupation v.rate v.dominates par.apos par.ellpos.le par.factor center nz med low
  obtain ⟨s,member,_⟩ := complete g.allV hu ok
  cases h : candidates vs es src dst x.c (RealCut.factor vs) (fun i => f i-m) with
  | nil => simp [h] at member
  | cons a rest =>
    obtain ⟨b,r⟩ := a
    have head : (b,r) ∈ candidates vs es src dst x.c (RealCut.factor vs) (fun i => f i-m) :=
      by rw [h]; exact List.mem_cons_self ..
    obtain ⟨hr,good⟩ := sound head
    obtain ⟨Y,sel,_⟩ := good_side g b (fun i => f i-m) r good
    exact ⟨b,r,Y,rfl,sel,f,m,b,r,center,nz,low,med,hr,sel,good⟩

section Counting
variable {α : Type}

/-- Merge using one comparison whenever both inputs are nonempty. -/
def mergeMeter (le : α → α → Bool) (xs ys : List α) : List α × ℕ :=
  match xs,ys with
  | [],l => (l,0)
  | l,[] => (l,0)
  | x::xs,y::ys =>
    if le x y then
      let a := mergeMeter le xs (y::ys)
      (x::a.1,a.2+1)
    else
      let a := mergeMeter le (x::xs) ys
      (y::a.1,a.2+1)

theorem mergeMeter_spec (le : α → α → Bool) (xs ys : List α) :
    (mergeMeter le xs ys).1 = List.merge xs ys le ∧
      (mergeMeter le xs ys).2 ≤ xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [mergeMeter]
  | cons x xs ih =>
    induction ys with
    | nil => simp [mergeMeter]
    | cons y ys jh =>
      rw [mergeMeter,List.cons_merge_cons]
      split
      · have h := ih (y::ys)
        simp only [h.1,true_and,List.length_cons]
        simp only [List.length_cons] at h
        omega
      · simp only [jh.1,true_and,List.length_cons]
        simp only [List.length_cons] at jh
        omega

/-- Instrumented merge sort. The depth is any integer d with n ≤ 2^d.
    The second return value counts all key comparisons. -/
def sortMeter (le : α → α → Bool) : ℕ → List α → List α × ℕ
  | 0, xs => (xs,0)
  | _+1, [] => ([],0)
  | _+1, [x] => ([x],0)
  | d+1, x::y::xs =>
    let lr := List.MergeSort.Internal.splitInTwo ⟨x::y::xs,rfl⟩
    let a := sortMeter le d lr.1
    let b := sortMeter le d lr.2
    let c := mergeMeter le a.1 b.1
    (c.1,a.2+b.2+c.2)

theorem sortMeter_spec (le : α → α → Bool) (d : ℕ) (xs : List α) (enough : xs.length ≤ 2^d) :
    (sortMeter le d xs).1 = xs.mergeSort le ∧
      (sortMeter le d xs).2 ≤ xs.length * d := by
  induction d generalizing xs with
  | zero =>
    match xs with
    | [] => simp [sortMeter]
    | [x] => simp [sortMeter]
    | x::y::xs => simp only [List.length_cons,pow_zero] at enough; omega
  | succ d ih =>
    match xs with
    | [] => simp [sortMeter]
    | [x] => simp [sortMeter]
    | x::y::xs =>
      let lr := List.MergeSort.Internal.splitInTwo ⟨x::y::xs,rfl⟩
      have left := lr.1.2
      have right := lr.2.2
      rw [pow_succ] at enough
      have sizes : lr.1.val.length + lr.2.val.length = (x::y::xs).length := by omega
      have a := ih lr.1.val (by omega)
      have b := ih lr.2.val (by omega)
      have c := mergeMeter_spec le (sortMeter le d lr.1.val).1 (sortMeter le d lr.2.val).1
      rw [sortMeter,List.mergeSort]
      constructor
      · exact c.1.trans (by rw [a.1,b.1])
      · have mc := c.2
        rw [show (sortMeter le d lr.1.val).1.length = lr.1.val.length by rw [a.1,List.length_mergeSort],
            show (sortMeter le d lr.2.val).1.length = lr.2.val.length by rw [b.1,List.length_mergeSort],sizes] at mc
        have sum := Nat.add_le_add (Nat.add_le_add a.2 b.2) mc
        rw [← Nat.add_mul,sizes,← Nat.mul_succ] at sum
        exact sum
end Counting

/-- Count key comparisons in sorting and event visits in scanning. -/
def measured (vs : List V) (es : List E) (src dst : E → V) (c : E → ℝ)
    (f : V → ℝ) (A : ℝ) (d : ℕ) : List ℝ × ℕ :=
  let q := sortMeter (fun x y : Event => decide (y.key ≤ x.key)) d (events vs es src dst c f)
  let hits := scan A (vs.length:ℝ) q.1 (top q.1) 0 0
  (hits.1,q.2+hits.2)

theorem measured_spec (vs : List V) (es : List E) (src dst : E → V) (c : E → ℝ)
    (f : V → ℝ) (A : ℝ) (d : ℕ) (enough : vs.length + 2 * es.length + 1 ≤ 2^d) :
    (measured vs es src dst c f A d).1 = (run vs es src dst c f A).1 ∧
      (measured vs es src dst c f A d).2 ≤ (vs.length + 2 * es.length + 1) * (d+1) := by
  let cmp := fun x y : Event => decide (y.key ≤ x.key)
  have bound := sortMeter_spec cmp d (events vs es src dst c f)
    ((event_count ..).trans_le enough)
  simp only [measured,cmp,run,ordered] at *
  rw [bound.1,visits,List.length_mergeSort]
  exact ⟨rfl, by rw [←event_count vs es src dst c f,Nat.mul_succ]
                 exact Nat.add_le_add_right bound.2 _⟩

/-- Measured two-sided sweep. The output thresholds agree with those used
    to construct the game step. The cost counts comparisons plus visits. -/
def both (vs : List V) (es : List E) (src dst : E → V) (c : E → ℝ)
    (A : ℝ) (t : V → ℝ) (d : ℕ) : List (Bool × ℝ) × ℕ :=
  let one := fun b => measured vs es src dst c (fun v => Sweep.part b (t v)) A d
  let pos := one true
  let neg := one false
  (pos.1.map (fun r => (true,r)) ++ neg.1.map (fun r => (false,r)), pos.2 + neg.2)

theorem both_spec (vs : List V) (es : List E) (src dst : E → V) (c : E → ℝ)
    (A : ℝ) (t : V → ℝ) (d : ℕ) (enough : vs.length + 2 * es.length + 1 ≤ 2^d) :
    (both vs es src dst c A t d).1 = candidates vs es src dst c A t ∧
      (both vs es src dst c A t d).2 ≤ 2 * (vs.length + 2 * es.length + 1) * (d+1) := by
  have each := fun b => measured_spec vs es src dst c (fun v => Sweep.part b (t v)) A d enough
  constructor
  · simp only [both,candidates,(each true).1,(each false).1]
  · rw [Nat.mul_assoc, two_mul]
    exact Nat.add_le_add (each true).2 (each false).2

/-- The same comparison counter serves for the vertex median and for each
    edge's median across probes. The middle entry is the upper median. -/
def medianMeter (vs : List V) (f : V → ℝ) (d : ℕ) : ℝ × ℕ :=
  let q := sortMeter (fun a b : ℝ => decide (a ≤ b)) d (vs.map f)
  (Sweep.middle q.1, q.2)

theorem median_spec (vs : List V) (f : V → ℝ) (d : ℕ) (enough : vs.length ≤ 2^d) :
    Sweep.Median vs (fun v => f v - (medianMeter vs f d).1) ∧
      (medianMeter vs f d).2 ≤ vs.length * d := by
  have p := sortMeter_spec (fun a b : ℝ => decide (a ≤ b)) d (vs.map f)
    (by simpa using enough)
  constructor
  · simp only [medianMeter,p.1]
    exact Sweep.middle_ok vs f
  · simpa only [medianMeter,List.length_map] using p.2

/-- Given the accepted energy vector f, construct the vertex list. The
    counter includes key comparisons at all three sorts, event visits in
    both scans and one visit per vertex for the final filter. -/
def choose (vs : List V) (es : List E) (src dst : E → V)
    (c : E → ℝ) (A : ℝ) (f : V → ℝ) (d : ℕ) : List V × ℕ :=
  let med := medianMeter vs f d
  let t := fun i => f i - med.1
  let q := both vs es src dst c A t d
  let sel := match q.1.head? with
    | none => []
    | some (b,r) => selected vs b t r
  (sel,med.2 + q.2 + vs.length)

theorem choose_step [DecidableEq V] {vs : List V} {es : List E} {src dst : E → V}
    {x : Walk V E ℝ} {lam load : E → ℝ} {f : V → ℝ}
    (g : Graph vs es src dst) (n : 2 ≤ vs.length)
    (v : Valid vs es src dst (RealCut.ell vs) lam load x)
    (center : total vs f = 0) (nz : 0 < total vs (fun i => f i * f i))
    (low : total es (fun e => x.w e * ((f (src e)-f (dst e))*(f (src e)-f (dst e)))) ≤
      total vs (fun i => f i * f i))
    (d : ℕ) (enough : vs.length + 2 * es.length + 1 ≤ 2^d) :
    let out := choose vs es src dst x.c (RealCut.factor vs) f d
    (∃ Y : Side ℝ vs, Y.val = out.1 ∧ Persistent.SweepStep vs es src dst x (RealCut.factor vs) Y) ∧
      out.2 ≤ (vs.length + 2 * (vs.length + 2 * es.length + 1)) * (d+1) := by
  obtain ⟨med,mwork⟩ := median_spec vs f d (by omega)
  obtain ⟨b,r,Y,head,sel,step⟩ := found_step g n v center nz med low
  have spec := both_spec vs es src dst x.c (RealCut.factor vs)
    (fun i => f i - (medianMeter vs f d).1) d enough
  constructor
  · refine ⟨Y,?_,step⟩
    simp only [choose,spec.1,head]
    exact sel
  · have bound := Nat.add_le_add_right (Nat.add_le_add mwork spec.2) vs.length
    rw [Nat.add_mul,Nat.mul_succ vs.length]
    exact bound.trans (by omega)

end UniformCut.SweepScan

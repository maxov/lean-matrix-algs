/-
  Charge the actual sparse scatters and the actual comparison and visit
  counts of the two branches. Scalars and solves use the block convention
  from WorkModel. An input frame records the result of the external solves
  and the test distribution. The work bound holds for every such frame,
  regardless of whether the numerical tolerances were met.
-/
import Applications.Cut.Uniform.Complexity.Theory.Model
import Applications.Cut.Uniform.Sweep.Theory.Scan

noncomputable section
namespace UniformCut.Metered
open CutCertificate RealCut Sides SparseTests Work
variable {V E I L : Type}

/-- Sort the measured probes separately on each edge. Count comparisons
    and allow a further linear pass for selection. -/
def batch (q h : ℕ) (es : List E) (samples : E → ℕ → ℝ) : (E → ℝ) × ℕ :=
  let js := List.range q
  let med := fun e => SweepScan.medianMeter js (samples e) h
  (fun e => (med e).1, (es.map (fun e => (med e).2 + q)).sum)

theorem batch_spec (q h : ℕ) (es : List E) (samples : E → ℕ → ℝ) (room : q ≤ 2^h) :
    (∀ e, Sweep.Median (List.range q) (fun j => samples e j - (batch q h es samples).1 e)) ∧
    (batch q h es samples).2 ≤ es.length * q * (h+1) := by
  have enough : (List.range q).length ≤ 2^h := by simpa using room
  have spec := fun e => SweepScan.median_spec (List.range q) (samples e) h enough
  dsimp only [batch]
  refine ⟨fun e => (spec e).1,?_⟩
  rw [mul_assoc]
  let count := fun e => (SweepScan.medianMeter (List.range q) (samples e) h).2 + q
  have ub : (es.map count).sum ≤ (es.map count).length • (q * (h+1)) := by
    apply List.sum_le_length_nsmul
    intro a ha
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp ha
    have he := (spec e).2
    rw [List.length_range] at he
    rw [Nat.mul_succ]
    exact Nat.add_le_add_right he _
  rw [List.length_map, smul_eq_mul] at ub
  exact ub

def medians (n d c : ℕ) := @batch E (72 * precision n d c) (probeDepth n d c)

theorem medians_spec (n d c : ℕ) (es : List E) (samples : E → ℕ → ℝ) :
    (∀ e, Sweep.Median (List.range (72 * precision n d c))
      (fun j => samples e j - (medians n d c es samples).1 e)) ∧
    (medians n d c es samples).2 ≤ medianCost n es.length d c := by
  unfold medians medianCost
  exact batch_spec _ _ es samples (probe_room n d c)

def slow (vs : List V) (es : List E) (src dst : E → V) (cap : E → ℝ) (f : V → ℝ) :=
  SweepScan.choose vs es src dst cap (factor vs) f (depth vs.length)

variable {vs : List V} {es : List E} {src dst : E → V} {is : List I}
  {ls : List L} {owner : L → V → Option I} {test : I → Side ℝ vs}

theorem slow_count (density : es.length ≤ vs.length^2) (cap : E → ℝ) (f : V → ℝ) :
    (slow vs es src dst cap f).2 ≤ sweepCost vs.length es.length := by
  have room := sweep_room density
  let d := depth vs.length
  let med := SweepScan.medianMeter vs f d
  have med_cost : med.2 ≤ vs.length * d := (SweepScan.median_spec vs f d (by unfold d; omega)).2
  let t := fun i => f i - med.1
  have both := (SweepScan.both_spec vs es src dst cap (factor vs) t d room).2
  change med.2 + (SweepScan.both vs es src dst cap (factor vs) t d).2 + vs.length ≤ _
  unfold sweepCost
  rw [Nat.mul_succ vs.length]
  unfold d at *
  omega

theorem slow_spec [DecidableEq V] {x : Walk V E ℝ} {lam load : E → ℝ} {f : V → ℝ}
    (g : Graph vs es src dst) (n : 2 ≤ vs.length) (density : es.length ≤ vs.length^2)
    (v : Valid vs es src dst (ell vs) lam load x)
    (center : total vs f = 0) (nz : 0 < total vs (fun i => f i * f i))
    (low : total es (fun e => x.w e * ((f (src e)-f (dst e))*(f (src e)-f (dst e)))) ≤
      total vs (fun i => f i * f i)) :
    ∃ Y : Side ℝ vs, Y.val = (slow vs es src dst x.c f).1 ∧
      Persistent.SweepStep vs es src dst x (factor vs) Y :=
  (SweepScan.choose_step g n v center nz low _ (sweep_room density)).1

variable [DecidableEq E] [DecidableEq I]

/-- Base mixing and the sparse transpose pass. One scatter update is
    assigned eight scalar blocks, including its coefficient and reads. -/
def pricePass (xs : List ((E ⊕ I) × E)) (cap : E ⊕ I → ℝ) (u base : E → ℝ)
    (p : E ⊕ I → ℝ) : (E → ℝ) × ℕ :=
  let a := prices xs cap u p
  (fun e => (base e + a.1 e)/2, 8 * a.2)

theorem price_spec [DecidableEq V] (g : Graph vs es src dst) (lay : Layout vs is test ls owner)
    (u base : E → ℝ) (p : E ⊕ I → ℝ) :
    let xs := entries es src dst ls owner
    let out := pricePass xs (capacities xs u).1 u base p
    ∀ e, 2*out.1 e = base e +
      total (tests es is) (fun j => p j * Persistent.tests vs es src dst u test j e) :=
  (price_iff g lay u base _ p).mp (fun _ => rfl)

def fast (n d c : ℕ) (es : List E) (xs : List ((E ⊕ I) × E)) (cap : E ⊕ I → ℝ)
    (u : E → ℝ) (K : ℝ) (w : E ⊕ I → ℝ) (samples : E → ℕ → ℝ) :
    ((E → ℝ) × (E ⊕ I → ℝ)) × ℕ :=
  let med := medians n d c es samples
  let a := scores xs cap u (fun e => Pricing.sketch (med.1 e))
  ((med.1, Weights.step K w a.1), med.2 + 8 * a.2)

theorem fast_spec [DecidableEq V] (g : Graph vs es src dst) (lay : Layout vs is test ls owner)
    (d c : ℕ) (u : E → ℝ) (K : ℝ) (w : E ⊕ I → ℝ) (samples : E → ℕ → ℝ) :
    let xs := entries es src dst ls owner
    let out := fast vs.length d c es xs (capacities xs u).1 u K w samples
    (∀ e, Sweep.Median (List.range (72 * precision vs.length d c))
      (fun j => samples e j - out.1.1 e)) ∧
    out.1.2 = Weights.step K w (Pricing.score es (Persistent.tests vs es src dst u test)
      (fun e => Pricing.sketch (out.1.1 e))) := by
  dsimp only [fast]
  exact ⟨(medians_spec vs.length d c es samples).1,
    update_eq g lay u (medians vs.length d c es samples).1 w K⟩

/-- A slow turn stops at the first hit, whose zero-based index fits in the
    power schedule. A fast turn solves the entire power and probe batches. -/
inductive Frame (V E I : Type) (n d c : ℕ) where
  | sweep (p : E ⊕ I → ℝ) (index : Fin (6 * precision n d c)) (cap : E → ℝ) (f : V → ℝ)
  | update (p w : E ⊕ I → ℝ) (samples : E → ℕ → ℝ)

structure Result (V E I : Type) where
  price : E → ℝ
  next : List V ⊕ ((E → ℝ) × (E ⊕ I → ℝ))
  systems : ℕ
  work : ℕ

/-- The fixed vector and weight passes are costed as in Work.callCost.
    Comparisons, event visits and scatters use the meters of the branch
    actually taken. Only the solves reached by that branch are charged. -/
def turn (vs : List V) (es : List E) (src dst : E → V) (is : List I)
    (xs : List ((E ⊕ I) × E)) (cap : E ⊕ I → ℝ) (u : E → ℝ) (K : ℝ)
    (d c sdd : ℕ) (fr : Frame V E I vs.length d c) : Result V E I :=
  let M := vs.length + es.length
  let fixed := fun s => s * (sdd + 16*M) + 16*(M + (tests es is).length)
  match fr with
  | .sweep p i a f =>
    let cost := iters vs + (i.val + 1)
    let price := pricePass xs cap u (uniform es) p
    let cut := slow vs es src dst a f
    ⟨price.1,.inl cut.1,cost,fixed cost + price.2 + cut.2⟩
  | .update p w samples =>
    let cost := perCallSolves vs d c
    let price := pricePass xs cap u (uniform es) p
    let step := fast vs.length d c es xs cap u K w samples
    ⟨price.1,.inr step.1,cost,fixed cost + price.2 + step.2⟩

theorem turn_bound (density : es.length ≤ vs.length^2) (src dst : E → V) (is : List I)
    (xs : List ((E ⊕ I) × E)) (cap : E ⊕ I → ℝ) (u : E → ℝ) (K : ℝ)
    (d c sdd : ℕ) (fr : Frame V E I vs.length d c) :
    let out := turn vs es src dst is xs cap u K d c sdd fr
    out.systems ≤ perCallSolves vs d c ∧
    out.work ≤ callCost vs.length es.length (tests es is).length xs.length
      (perCallSolves vs d c) d c sdd := by
  cases fr with
  | sweep p i a f =>
    have h : iters vs + (i.val + 1) ≤ perCallSolves vs d c := by
      have := i.isLt
      unfold perCallSolves
      omega
    have hh := Nat.mul_le_mul_right (sdd + 16 * (vs.length + es.length)) h
    have slow_work := slow_count (src := src) (dst := dst) density a f
    dsimp only [turn]
    refine ⟨h,?_⟩
    simp only [callCost,pricePass,prices,scatter_cost]
    omega
  | update p w samples =>
    have med_work := (medians_spec vs.length d c es samples).2
    dsimp only [turn]
    refine ⟨le_rfl,?_⟩
    simp only [callCost,pricePass,prices,fast,scores,scatter_cost]
    omega

/-- One initial stream pass for capacities, followed by the calls recorded.
    The pair gives the solve count and the real-RAM block count. -/
def bill (vs : List V) (es : List E) (src dst : E → V) (is : List I)
    (ls : List L) (owner : L → V → Option I) (u : E → ℝ) (K : ℝ)
    (d c setup sdd : ℕ) (frames : List (Frame V E I vs.length d c)) : ℕ × ℕ :=
  let xs := entries es src dst ls owner
  let cap := capacities xs u
  let init := initialCost vs.length es.length ls.length (tests es is).length cap.2 setup
  let readings := frames.map (turn vs es src dst is xs cap.1 u K d c sdd)
  ((readings.map Result.systems).sum,init + (readings.map Result.work).sum)

private theorem aggregate {A B : Type} (xs : List A) (f : A → B) (read : B → ℕ)
    {k b : ℕ} (len : xs.length ≤ k) (h : ∀ x, read (f x) ≤ b) :
    ((xs.map f).map read).sum ≤ k * b := by
  let ys := (xs.map f).map read
  have le : ys.sum ≤ ys.length • b := by
    apply List.sum_le_length_nsmul
    intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    exact h a
  simp only [ys,List.length_map,smul_eq_mul] at le
  exact le.trans (Nat.mul_le_mul_right b len)

theorem bill_bound (density : es.length ≤ vs.length^2) (src dst : E → V) (is : List I)
    (ls : List L) (owner : L → V → Option I) (u : E → ℝ) (K : ℝ)
    (d c setup sdd : ℕ) (frames : List (Frame V E I vs.length d c))
    (limit : frames.length ≤ Observed.limit es is K) :
    let out := bill vs es src dst is ls owner u K d c setup sdd frames
    out.1 ≤ solves vs es is K d c ∧
      out.2 ≤ totalCost vs es src dst is ls owner K d c setup sdd := by
  let xs := entries es src dst ls owner
  let cap := capacities xs u
  have b := turn_bound density src dst is xs cap.1 u K d c sdd
  dsimp only [bill,totalCost,solves]
  constructor
  · exact aggregate frames _ Result.systems limit (fun fr => (b fr).1)
  · have cap_eq : cap.2 = xs.length := scatter_cost xs Prod.fst (fun x => u x.2)
    apply Nat.add_le_add
    · rw [show (capacities (entries es src dst ls owner) u).2 =
        (entries es src dst ls owner).length from cap_eq]
    · exact aggregate frames _ Result.work limit (fun fr => (b fr).2)

/-- Polylogarithmic overhead for these measured branches, for any sequence
    of no more than the scheduled number of calls. -/
theorem near_linear (g : Graph vs es src dst) (lay : Layout vs is test ls owner)
    (u : E → ℝ) (K : ℝ) (d c : ℕ) (hd : 1 ≤ d) (hn : 2 ≤ vs.length)
    (density : es.length ≤ vs.length^2) (ne : is ≠ [])
    (hk : 1 ≤ K) (top : K ≤ ((bits vs.length ^ d : ℕ) : ℝ))
    (levels : ls.length ≤ bits vs.length ^ d) (setup sdd : ℕ)
    (setup_le : setup ≤ (vs.length + es.length) * bits vs.length ^ d)
    (sdd_le : sdd ≤ (vs.length + es.length) * bits vs.length ^ d)
    (frames : List (Frame V E I vs.length d c))
    (limit : frames.length ≤ Observed.limit es is K) :
    let cost := bill vs es src dst is ls owner u K d c setup sdd frames
    cost.1 ≤ 400 * (3*d+c+4) * (bits vs.length ^ d)^4 ∧
    cost.2 ≤ 10000 * (3*d+c+4)^2 * (vs.length + es.length) * (bits vs.length ^ d)^5 := by
  have b := bill_bound density src dst is ls owner u K d c setup sdd frames limit
  have h := budget g lay d c hd hn density ne hk top levels setup sdd setup_le sdd_le
  exact ⟨b.1.trans h.1,b.2.trans h.2⟩

end UniformCut.Metered

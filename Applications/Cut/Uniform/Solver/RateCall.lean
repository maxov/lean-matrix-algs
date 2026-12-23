import Applications.Cut.Uniform.Solver.RateLoop
import Applications.Cut.Uniform.Solver.WalkCall

/-! Turn prices into walk rates through the adaptive checked solver.
The output satisfies the same call and conditioning predicates used by
the game, including the bounds for the next walk system. -/
noncomputable section
namespace UniformCut.RAM.RateLoop
open MatrixAlgorithms GraphAlgorithms.Elim Conditioning RealCut CutCertificate Sides
variable {n m k p : ℕ} {J : Type} (G : GraphAlgorithms.Graph n m)
  {t : ℝ} {F X : Side ℝ (List.finRange n)} {js : List J}
  {Q : J → Vec m} {weights shares : J → ℝ} {lam c : Vec m} {α : Vec n}
local notation "vs" => List.finRange n
local notation "es" => List.finRange m

def rates (A : GraphAlgorithms.Graph n m) (α : Vec n) (p j w : ℕ) (a : Tape n m k) : Vec m :=
  let h := occupation A α p j w a (rounds n)
  fun e => A.weight e * (h (A.src e) + h (A.dst e))

def walkGraph (A : GraphAlgorithms.Graph n m) (α : Vec n) (p j w : ℕ) (a : Tape n m k) :
    GraphAlgorithms.Graph n m := by
  have nn (r : ℕ) (i) : 0 ≤ occupation A α p j w a r i := by
    cases r with
    | zero => exact zero_le_one
    | succ r =>
      rw [occupation]
      split
      · exact RAMLib.Approximation.Root.nonneg ..
      · exact le_rfl
  exact ⟨A.src,A.dst,rates A α p j w a,
    fun e => mul_nonneg (A.nonneg e) (add_nonneg (nn _ _) (nn _ _))⟩

abbrev Supply (n m k : ℕ) := Tape n m k × Adaptive.Tickets n m k

def trial (A : GraphAlgorithms.Graph n m) (edges : ∀ e, A.src e ≠ A.dst e)
    (α : Vec n) (B : Incidence.Sampler) (p j w k : ℕ) : SC.DrawLaw (Supply n m k) :=
  (distribution A edges α j w B p k).pair fun a =>
    B.law (walkGraph A α p j w a) 1 (fun _ => one_pos) k

def Certified (edges : ∀ e, G.src e ≠ G.dst e) (t : ℝ) (X : Side ℝ vs) (js : List J)
    (Q : J → Vec m) (weights shares : J → ℝ) (lam c : Vec m) (α : Vec n)
    (A : GraphAlgorithms.Graph n m) (p j w : ℕ) (u : Supply n m k) : Prop :=
  Sound A α p j w u.1 ∧
    ∃ s : Observed.Plan (graph G edges),
      s.x.c = c ∧ s.x.w = rates A α p j w u.1 ∧
      s.x.h = occupation A α p j w u.1 (rounds n) ∧ s.x.alpha = α ∧ s.lam = lam ∧
      Persistent.Call vs es G.src G.dst js Q (Clipping.clip vs es t G.weight)
        (uniform es) (factor vs) (ell vs) weights X shares lam s.load s.x ∧
      Box vs es s.x lam ∧ WalkCall.Reusable (walkGraph A α p j w u.1) p j k u.2 ∧
      WalkCall.Branches (edges := edges) s p j
        (WalkCall.solve (edges := edges) s p j w u.2)

/-- The rate tape fixes the plan and the next solver law. One shared
walk supply then suffices for all bounded starting vectors and probes. -/
theorem call (edges : ∀ e, G.src e ≠ G.dst e) (hn : 2 ≤ n)
    (conn : Network.Connected es G.src G.dst)
    (cert : Clipping.Certificate vs es G.src G.dst G.weight t F)
    (ne : js ≠ []) (wp : ∀ i, 0 < weights i)
    (qp : ∀ i e, 0 ≤ Q i e) (qu : ∀ i, total es (Q i) = 1)
    (norm : ∀ i, weights i = total js weights * shares i)
    (price : ∀ e, 2 * lam e = uniform es e + total js (fun i => shares i * Q i e))
    (scale : ∀ e, value vs es (Clipping.clip vs es t G.weight) G.src G.dst X * c e =
      2 * factor vs * Clipping.clip vs es t G.weight e)
    (degree : ∀ i, total vs (Ground.adj es G.src G.dst lam i) = 2 * α i)
    (B : Incidence.Sampler) (j w : ℕ) (room : Work.bits n ≤ p) (hk : 0 < k)
    (wide : Cslib.WordRAM.logWidth 12 (Incidence.Machine.scale n m (logCopies n k)
      (solverBits p j)) ≤ w) :
    ∃ nn : ∀ e, 0 ≤ raw vs c lam e,
      let A : GraphAlgorithms.Graph n m := ⟨G.src,G.dst,raw vs c lam,nn⟩
      (trial A edges α B p j w k).mean (fun u => SC.miss
        (Certified G edges t X js Q weights shares lam c α A p j w u)) ≤
        (rounds n + 1 : ℝ) * (4 / (k:ℝ)) := by
  have cnt (i : ℕ) : count ℝ (List.finRange i) = i := by simp [count,count_list]
  have size : 2 ≤ (vs).length := by simpa using hn
  have mp : 0 < count ℝ es := zero_lt_one.trans_le (Clipping.edges cert)
  have np : 0 < count ℝ vs := zero_lt_one.trans_le (Clipping.vertices F)
  have hm : 0 < m := by rw [cnt] at mp; exact_mod_cast mp
  have density : m ≤ n^2 := by simpa using cert.length_bound
  let g := graph G edges
  obtain ⟨unit,prices⟩ := price_box g mp ne wp qp qu norm price
  have ar := raw_rates g size conn cert X scale prices
  have nn (e) : 0 ≤ raw vs c lam e := le_trans
    (by unfold aDen cDen spread; positivity) (ar e).1
  let A : GraphAlgorithms.Graph n m := ⟨G.src,G.dst,raw vs c lam,nn⟩
  have floor (i) : 2 * (8 * (m:ℝ))⁻¹ ≤ α i := by
    have h := degree_floor g size conn mp (fun e => (prices e).1) degree i
    rw [cnt,mul_inv_rev] at h
    rw [mul_inv_rev]
    linarith
  have mass := WalkChoice.alpha_unit vs es G.src G.dst lam α g.ndV g.allV unit degree
  have upper (e) : A.weight e ≤ aMax n m := by simpa only [cnt] using (ar e).2
  refine ⟨nn,?_⟩
  dsimp only [trial,SC.DrawLaw.pair]
  rw [add_mul (rounds n : ℝ),one_mul (4 / (k:ℝ))]
  refine SC.DrawLaw.risk_then _ _
    (risk A edges α j w B hn hm density room hk wide floor mass upper) (by positivity) ?_
  intro a ok
  have prec : 2 * accuracy p j ≤ SDD.rate_precision vs es := by
    simpa only [SDD.rate_precision,cnt,inv_inv,rateTarget] using
      (precision_bounds_with_slack hn hm density room j).1
  obtain ⟨β,tv,load,P,valid,box⟩ :=
    (SDD.rate_walk g size conn cert ne wp qp qu norm price scale degree
      (occupation A α p j w a) (fun r i => (occupation A α p j w a (r+1) i)^2) rfl
      (fun r hr i => by rw [(ok.1 r hr).2.2.1 i]; exact SDD.root_identity ..)
      (fun r hr => (ok.1 r hr).2.2.2.2)
      (by unfold accuracy; positivity) prec (w := rates A α p j w a) (fun _ => rfl)).2
  let s : Observed.Plan g :=
    ⟨⟨c,rates A α p j w a,tv,occupation A α p j w a (rounds n),α,β,P⟩,lam,load,valid.valid⟩
  refine ((B.law (walkGraph A α p j w a) 1 (fun _ => one_pos) k).miss_mono ?_).trans
    (WalkCall.risk (edges := edges) s B hn hm density room hk box wide)
  exact fun u branches => ⟨ok,s,rfl,rfl,rfl,rfl,rfl,valid,box,branches⟩

end UniformCut.RAM.RateLoop

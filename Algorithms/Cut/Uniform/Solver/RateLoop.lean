import Algorithms.Cut.Uniform.Solver.Adaptive
import Algorithms.Cut.Uniform.Solver.Theory.RateRounding
import Algorithms.Foundations.Probability.Trajectory

/-! Adaptive occupation iteration. Each shifted system uses the square
roots rounded down by bisection on the preceding checked RAM output. A timeout, rejection or
invalid diagonal yields a zero vector for the rest of the iteration. -/
noncomputable section
namespace UniformCut.RAM.RateLoop
open MatrixAlgorithms GraphAlgorithms GraphAlgorithms.Elim Conditioning RealCut UniformCut.RAM.Adaptive
open Classical
variable {n m k : ℕ} (G : GraphAlgorithms.Graph n m) (edges : ∀ e, G.src e ≠ G.dst e)
  (α : Vec n) (p j w : ℕ)

abbrev rounds (n : ℕ) := iters (List.finRange n)
abbrev Tape (n m k : ℕ) := Fin (rounds n) → Tickets n m k

def InRange (h : Vec n) :=
  SDD.Bounds (fun i => (h i)⁻¹) G.weight 1 (8*m) (aMax n m)

def query (h : Vec n) : Request n m :=
  if b : InRange G h then .rate G (fun i => (h i)⁻¹) edges b else .idle

def probe (r : ℕ) (h : Vec n) (u : Tickets n m k) : Option (Vec n) :=
  if b : InRange G h then
    runChecked G _ (SDD.Bounds.pos b) (logCopies_pos n k) (SDD.target (rounds n) r α)
      (solverBits p j) u (rateTarget n m) w (checkedLimit n m k (solverBits p j))
  else none

def step (s : ℕ × Vec n) (u : Tickets n m k) : ℕ × Vec n :=
  (s.1+1,fun i => SDD.roundedRoot (solverBits p j) ((probe G α p j w s.1 s.2 u).getD 0 i))

def occupation (t : Tape n m k) : ℕ → Vec n
  | 0 => 1
  | r+1 => if hr : r < rounds n then
      (step G α p j w (r,occupation t r) (t ⟨r,hr⟩)).2
    else 0

def outputs (t : Tape n m k) (r : ℕ) :=
  if hr : r < rounds n then probe G α p j w r (occupation G α p j w t r) (t ⟨r,hr⟩)
  else none

def Accurate (t : Tape n m k) : Prop :=
  let h := occupation G α p j w t
  let out := outputs G α p j w t
  ∀ r, r < rounds n →
    let y := (out r).getD 0
    out r = some y ∧ (∀ i, 0 < y i) ∧
      (∀ i, h (r+1) i = SDD.roundedRoot (solverBits p j) (y i)) ∧
      SDD.Approx (List.finRange n) (List.finRange m) G.src G.dst (fun i => (h r i)⁻¹)
        G.weight (SDD.target (rounds n) r α) y (accuracy p j) ∧
      SDD.Approx (List.finRange n) (List.finRange m) G.src G.dst (fun i => (h r i)⁻¹)
        G.weight (SDD.target (rounds n) r α) (fun i => (h (r+1) i)^2) (2 * accuracy p j)

/-- Observable requirements of the resident solve on a reached request. -/
def Accepts (s : ℕ × Vec n) (u : Tickets n m k) :=
  ∃ box : InRange G s.2, Elim.Incidence.Sampler.Fast G _ (SDD.Bounds.pos box) k u ∧
    ∃ y, probe G α p j w s.1 s.2 u = some y

def Sound (t : Tape n m k) :=
  Accurate G α p j w t ∧ SC.During (step G α p j w) (Accepts G α p j w)
    (rounds n) (0,1) t

def legal (s : ℕ × Vec n) := success p j k (query G edges s.2)

variable {p}
theorem sound (hn : 2 ≤ n) (hm : 0 < m) (density : m ≤ n^2) (room : Work.bits n ≤ p)
    (wide : Cslib.WordRAM.logWidth 12 (Incidence.Machine.scale n m (logCopies n k)
      (solverBits p j)) ≤ w)
    (floor : ∀ i, 2 * (8 * (m:ℝ))⁻¹ ≤ α i)
    (unit : CutCertificate.total (List.finRange n) α = 1)
    (weight : ∀ e, G.weight e ≤ aMax n m) (t : Tape n m k)
    (ok : SC.During (step G α p j w) (legal G edges p j) (rounds n) (0,1) t) :
    Sound G α p j w t := by
  let h := occupation G α p j w t
  let out := outputs G α p j w t
  let y := fun r => (out r).getD 0
  let q := (8 * (m:ℝ))⁻¹
  have pos : 0 < q := by unfold q; positivity
  have one : q ≤ 1 := inv_le_one_of_one_le₀ (by
    have : (1:ℝ) ≤ m := by exact_mod_cast hm
    linarith)
  have wn : 0 ≤ aMax n m := by unfold aMax cMax spread; positivity
  have advance := ok.along (fun r => (r,h r)) rfl (by
    intro r hr
    simp only [h,occupation,dite_eq_left hr]; rfl)
  have root (r) (hr : r < rounds n) (i) : h (r+1) i = SDD.roundedRoot (solverBits p j) (y r i) := by
    simp only [h,occupation,dite_eq_left hr,y,out,outputs,step]
  have solve (r) (hr : r < rounds n) (prev : ∀ i, q ≤ h r i ∧ h r i ≤ 1) :
      out r = some (y r) ∧ SDD.Approx (List.finRange n) (List.finRange m)
        G.src G.dst (fun i => (h r i)⁻¹) G.weight (SDD.target (rounds n) r α) (y r)
          (accuracy p j) := by
    have box : InRange G (h r) := by
      refine ⟨one_pos,by positivity,wn,?_,fun e => ⟨G.nonneg e,weight e⟩⟩
      intro i
      refine ⟨(one_le_inv₀ (pos.trans_le (prev i).1)).mpr (prev i).2,?_⟩
      simpa only [q,inv_inv] using inv_anti₀ pos (prev i).1
    have timed := advance r hr
    simp only [legal,query,dite_eq_left box,success] at timed
    have size := SDD.target_size (graph G edges) hr
      (fun i => lt_of_lt_of_le (mul_pos (by norm_num : (0:ℝ)<2) pos) (floor i)) unit
    obtain ⟨z,eq,_,approx⟩ := timed.2.run (SDD.Bounds.pos box) (logCopies_pos n k) _ size wide
    have result : out r = some z := by
      simp only [out,outputs,dite_eq_left hr,probe]
      rw [dite_eq_left box]
      exact eq
    simp only [y,result,Option.getD_some]
    exact ⟨trivial,approx⟩
  have prec := (precision_bounds hn hm density room j).1
  have slack := (precision_bounds_with_slack hn hm density room j).1
  rw [rateTarget] at prec slack
  let z := fun r i => (h (r+1) i)^2
  have rounded (r) (hr : r < rounds n) (prev : ∀ i, q ≤ h r i ∧ h r i ≤ 1) :
      SDD.Approx (List.finRange n) (List.finRange m) G.src G.dst (fun i => (h r i)⁻¹)
        G.weight (SDD.target (rounds n) r α) (z r) (2 * accuracy p j) := by
    simp only [z,root r hr]
    exact SDD.rate_rounded (graph G edges) hr pos one floor unit prev wn
      (fun e => ⟨G.nonneg e,weight e⟩) (solve r hr prev).2
      (by simpa only [q,inv_inv,accuracy] using prec)
  have rootEq (r) (hr : r < rounds n) (i) : h (r+1) i = Real.sqrt (z r i) := by
    unfold z
    rw [root r hr i]
    exact SDD.root_identity ..
  obtain ⟨bounds,_,_⟩ := SDD.rate_trace_of_bounded (graph G edges) pos one floor unit wn
    (fun e => ⟨G.nonneg e,weight e⟩) h z rfl rootEq rounded
    (by unfold accuracy; positivity) (by simpa only [q,inv_inv] using slack)
  have accepts : SC.During (step G α p j w) (Accepts G α p j w) (rounds n) (0,1) t := by
    apply SC.during_of_along (fun r => (r,h r)) rfl
      (fun r hr => by simp only [h,occupation,dite_eq_left hr]; rfl)
    intro r hr
    have eq := (solve r hr (bounds r hr.le)).1
    simp only [out,outputs,dite_eq_left hr] at eq
    have box : InRange G (h r) := by
      by_contra bad
      simp [probe] at eq
      exact bad eq.choose
    have legalStep := advance r hr
    simp only [legal,query,dite_eq_left box,success] at legalStep
    exact ⟨box,legalStep.1,_,eq⟩
  refine ⟨?_,accepts⟩
  intro r hr
  have s := solve r hr (bounds r hr.le)
  have yp := (SDD.rate (graph G edges) hr pos floor unit (bounds r hr.le) wn
    (fun e => ⟨G.nonneg e,weight e⟩) s.2 (by unfold accuracy; positivity)
    (by simpa only [q,inv_inv] using prec)).1
  exact ⟨s.1,yp,root r hr,s.2,rounded r hr (bounds r hr.le)⟩

def distribution (B : Incidence.Sampler) (p k : ℕ) : SC.DrawLaw (Tape n m k) :=
  SC.DrawLaw.tape (fun s => law B k (query G edges s.2)) (step G α p j w) (rounds n) (0,1)

theorem risk (B : Incidence.Sampler) (hn : 2 ≤ n) (hm : 0 < m) (density : m ≤ n^2)
    (room : Work.bits n ≤ p) (hk : 0 < k)
    (wide : Cslib.WordRAM.logWidth 12 (Incidence.Machine.scale n m (logCopies n k)
      (solverBits p j)) ≤ w)
    (floor : ∀ i, 2 * (8 * (m:ℝ))⁻¹ ≤ α i)
    (unit : CutCertificate.total (List.finRange n) α = 1)
    (weight : ∀ e, G.weight e ≤ aMax n m) :
    (distribution G edges α j w B p k).mean (fun t => SC.miss (Sound G α p j w t))
      ≤ rounds n * (4 / (k:ℝ)) := by
  have h := SC.DrawLaw.during (fun s => law B k (query G edges s.2)) (step G α p j w)
    (I := fun _ => True) (check := legal G edges p j) (ε := 4/(k:ℝ)) (by positivity)
    (fun s _ => by simpa only [and_true,legal] using
      UniformCut.RAM.Adaptive.one B hn hm density room hk j (query G edges s.2))
    (rounds n) (s := (0,1)) trivial
  refine le_trans ?_ h
  apply SC.DrawLaw.mono
  intro t
  have imp := sound G edges α j w hn hm density room wide floor unit weight t
  unfold SC.miss
  split_ifs <;> norm_num
  exact absurd (imp (by assumption)) (by assumption)

end UniformCut.RAM.RateLoop

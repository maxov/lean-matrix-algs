import Applications.Cut.Uniform.Solver.Adaptive
import Applications.Cut.Uniform.Solver.Theory.RateWalk
import Applications.Cut.Uniform.Trials.Theory.Tape

/-! A single solver supply serves the power iteration and all probes of
a fixed walk. Its success event is uniform in the bounded right sides,
including the recentred outputs selected by earlier solves. -/
noncomputable section
namespace UniformCut.RAM.WalkCall
open MatrixAlgorithms GraphAlgorithms.Elim Conditioning RealCut CutCertificate Sides Spectral
variable {n m p j w k : ℕ} {G : GraphAlgorithms.Graph n m} {edges : ∀ e, G.src e ≠ G.dst e}
  (s : Observed.Plan (graph G edges))
local notation "vs" => List.finRange n
local notation "es" => List.finRange m

def network : GraphAlgorithms.Graph n m :=
  ⟨G.src,G.dst,s.x.w,fun e => (s.valid.ratePos e).le⟩

def solve (p j w : ℕ) (u : Adaptive.Tickets n m k) (rhs : Vec n) : Vec n :=
  (runChecked (network (edges := edges) s) 1 (fun _ => one_pos) (logCopies_pos n k) rhs
    (solverBits p j) u (absolute p) w (checkedLimit n m k (solverBits p j))).getD 0

def center (z : Vec n) : Vec n := fun i => z i - Tape.mean vs z

def power (f : Vec n → Vec n) (z : Vec n) : ℕ → Vec n
  | 0 => center z
  | r+1 => center (f (power f z r))

def estimate (f : Vec n → Vec n) (js : List ℕ) (g : ℕ → Vec n) (e : Fin m) :=
  Sweep.middle (Sweep.sorted (js.map (fun i => Sketch.sample G.src G.dst s.x.w s.x.c (f (g i)) e)))

def Hit (v : Vec n) := 0 < dot vs v v ∧ form es G.src G.dst s.x.w v v ≤ dot vs v v

def Branches (p j : ℕ) (f : Vec n → Vec n) : Prop :=
  let C := (2:ℝ)^(p*j)
  ∀ (z : Vec n) (J : ℕ) (g : ℕ → Vec n) (js : List ℕ),
    dot vs z z ≤ C^2 → (∀ i, dot vs (g i) (g i) ≤ C^2) →
    let v := power f z
    (∀ i, i < J → Hit (edges := edges) s (v (i+1)) →
      ∃ Y : Side ℝ vs, Y.val = (SweepScan.choose vs es G.src G.dst s.x.c (factor vs) (v (i+1))
        (Tape.sortDepth n m)).1 ∧ Persistent.SweepStep vs es G.src G.dst s.x (factor vs) Y) ∧
    ((∀ i, i < J → ¬ Hit (edges := edges) s (v (i+1))) →
      dot vs (v J) (v J) ≤ C^2 ∧
      (∃ a : Observed.Miss vs es G.src G.dst s.x, a.g = v ∧ a.steps = J ∧ a.τ = absolute p) ∧
      ∃ b : Observed.Batch vs es G.src G.dst s.x (estimate (edges := edges) s f js g),
        b.probes = js ∧ b.g = g ∧ b.y = f ∘ g ∧ b.τ = absolute p)

theorem branches (hn : 2 ≤ n) (hm : 0 < m) (density : m ≤ n^2)
    (room : Work.bits n ≤ p) (box : Box vs es s.x s.lam) (f : Vec n → Vec n)
    (approx : ∀ rhs, dot vs rhs rhs ≤ ((2:ℝ)^(p*j))^2 →
      SDD.Approx vs es G.src G.dst (fun _ => 1) s.x.w rhs (f rhs) (accuracy p j)) :
    Branches (edges := edges) s p j f := by
  unfold Branches
  intro C z J g js size norm v
  have cnt (i : ℕ) : count ℝ (List.finRange i) = i := by simp [count,count_list]
  have np : 0 < count ℝ vs := by rw [cnt]; exact_mod_cast (show 0 < n by omega)
  have mp : 0 < count ℝ es := by rw [cnt]; positivity
  have len : 2 ≤ (vs).length := by simpa using hn
  have centered (x : Vec n) : total vs (center x) = 0 := by
    unfold center
    rw [CutEntropy.total_sub vs x (fun _ => Tape.mean vs x),total_const,Tape.mean]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (bounds vs len).1.vertices.ne').symm
  have zero (i) : total vs (v i) = 0 := by
    cases i <;> simp only [v,power,centered]
  constructor
  · intro i _ hit
    have depth := Tape.sortDepth_spec n m
    exact (SweepScan.choose_step (graph G edges) len s.valid (zero (i+1)) hit.1 hit.2 _
      (by simpa using depth)).1
  intro failed
  have start : dot vs (v 0) (v 0) ≤ C^2 := by
    have h := Ground.centered_norm vs (v 0) (-Tape.mean vs z) (zero 0)
    simp only [v,power,center,sub_neg_eq_add,sub_add_cancel] at h
    exact h.trans size
  have cp : (1:ℝ) ≤ C := one_le_pow₀ (by norm_num)
  have nn := zero_le_one.trans cp
  have small : absolute p ≤ C := (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))).trans cp
  obtain ⟨lo,tol,_,tiny,_,hi⟩ := bit_bounds (b := j) len mp
    (by rw [cnt,cnt]; exact_mod_cast density) (by simpa using room) nn le_rfl
  let shift := fun i => Tape.mean vs (f (v i))
  have eq (i) : (fun a => v (i+1) a + shift i) = f (v i) := by
    funext a
    simp only [v,power,center,shift,sub_add_cancel]
  obtain ⟨sizes,a,ha,_,steps,precision⟩ := SDD.power_miss_of_bounded (graph G edges) np mp box
    v shift J (fun i _ => zero i) start tol.le small lo.le hi
    (fun i _ bound => by rw [eq]; exact approx _ bound)
    (fun i lt nz low => failed i lt ⟨nz,low⟩)
  refine ⟨sizes J le_rfl,⟨a,ha,steps,precision⟩,?_⟩
  exact SDD.sketch_batch (graph G edges) np mp box g (f ∘ g) js (fun _ => 0)
    (estimate (edges := edges) s f js g) norm nn tol.le (by linarith) lo.le hi
    (fun i => approx _ (norm i)) (fun e => by
      simp only [sub_zero,Function.comp_apply]
      exact Sweep.middle_ok js (fun i => Sketch.sample G.src G.dst s.x.w s.x.c (f (g i)) e))

/-- The same compact supply must support every bounded right-hand
side chosen by the power and sketch loops. -/
def Reusable (G : GraphAlgorithms.Graph n m) (p j k : ℕ) (u : Adaptive.Tickets n m k) :=
  Incidence.Sampler.Fast G 1 (fun _ => one_pos) k u ∧
    Timed G 1 (solverBits p j) (logCopies n k)
      (solveLimit n m (logCopies n k) k (solverBits p j)) (2^(p*j)) (absolute p) u

theorem risk (B : Incidence.Sampler) (hn : 2 ≤ n) (hm : 0 < m) (density : m ≤ n^2)
    (room : Work.bits n ≤ p) (hk : 0 < k) (box : Box vs es s.x s.lam)
    (wide : Cslib.WordRAM.logWidth 12 (Incidence.Machine.scale n m (logCopies n k)
      (solverBits p j)) ≤ w) :
    (B.law (network (edges := edges) s) 1 (fun _ => one_pos) k).mean
      (fun u => SC.miss (Reusable (network (edges := edges) s) p j k u ∧
        Branches (edges := edges) s p j
        (solve (edges := edges) s p j w u))) ≤ 4 / (k:ℝ) := by
  have bound : SDD.Bounds (1 : Vec n) (network (edges := edges) s).weight 1 1 (wMax n m) := by
    refine ⟨one_pos,one_pos,by unfold wMax aMax cMax spread; positivity,
      fun _ => ⟨le_rfl,le_rfl⟩,fun e => ⟨(s.valid.ratePos e).le,?_⟩⟩
    simpa [count,count_list,network] using (box.walk e).2
  let a : Adaptive.Request n m := .walk (network (edges := edges) s) edges bound
  refine ((Adaptive.law B k a).miss_mono (P := Adaptive.success p j k a) ?_).trans
    (Adaptive.one B hn hm density room hk j a)
  intro u good
  change _ ∧ Timed _ _ _ _ _ _ _ _ at good
  refine ⟨good,?_⟩
  apply branches (edges := edges) s hn hm density room box
  intro rhs norm
  obtain ⟨y,eq,_,approx⟩ := good.2.run bound.pos (logCopies_pos n k) rhs norm wide
  unfold solve checkedLimit
  rw [eq,Option.getD_some]
  exact approx

end UniformCut.RAM.WalkCall

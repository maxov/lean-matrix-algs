import RealRAM.Touches
import GraphAlgorithms.Banked.RawQuery
import UniformCut.SampledTrial
import UniformCut.CheckResidual

/-! Check the raw solution before recentering. The verifier is sound on
every tape. Acceptance within a step budget is a separate random event. -/
namespace UniformCut.RAM
noncomputable section
open RealRAM MatrixAlgorithms.SparseFactor GraphAlgorithms.Elim
variable {n m r k p limit : ℕ} (G : RealRAM.Graph n m) {d rhs : Vec n} {L D W C τ : ℝ}

def checkedSolve := (Incidence.builder ;; program) ;; checkResidual

def checkInput (d rhs : Vec n) (p r : ℕ) (τ : ℝ)
    (w : Incidence.Supply (n+1) ((m+n)*r)) : Assertion :=
  fun s => Incidence.Source G d rhs p r w s ∧ s.scalar 28 0 = τ

theorem checkInput_exists (d rhs : Vec n) (p r : ℕ) (τ : ℝ)
    (w : Incidence.Supply (n+1) ((m+n)*r)) :
    ∃ s, checkInput G d rhs p r τ w s := by
  let s := Incidence.encode G d rhs p r w
  have h := Incidence.encode_spec G d rhs p r w
  have f := (ScalarFrame.refl 28 s).write 0 τ
  refine ⟨s.write 28 0 τ, ⟨⟨h.1.graph.keep f (by decide), f.keep (by decide) h.1.diag,
    f.keep (by decide) h.1.rhs⟩,h.2.1,h.2.2.1,?_⟩,by simp [Memory.write]⟩
  obtain ⟨pick,u,v⟩ := h.2.2.2
  exact ⟨fun i => by rw [f.scalar 24 (by decide)]; exact pick i,
    fun i j => by rw [f.scalar 25 (by decide)]; exact u i j,
    fun i j => by rw [f.scalar 26 (by decide)]; exact v i j⟩

theorem threshold {s : Memory} (h : s.scalar 28 0 = τ) :
    (RealRAM.run (Incidence.builder ;; program) emptyEnv s).value.scalar 28 0 = τ := by
  rw [((Incidence.builder ;; program).frame emptyEnv s).scalar 28
    (Code.untouched.mp (by decide)),h]

private theorem run_cost (pos : ∀ i, 0 < d i) (hr : 0 < r)
    (w : Incidence.Supply (n+1) ((m+n)*r)) :
    Hoare (Incidence.builder ;; program) (Incidence.Source G d rhs p r w)
      (Input G d rhs) (bill n m r p (Incidence.outcome G d pos hr w)) := by
  let z := Incidence.outcome G d pos hr w
  have build : Hoare Incidence.builder (Incidence.Source G d rhs p r w)
      (fun t => Input G d rhs t ∧ t.nat 0 2 = p ∧ t.nat 0 3 ≤ z.draws)
      (Incidence.budget n m r z) := by
    intro s h
    obtain ⟨_,inp,prec,packed,tm⟩ := Incidence.builder_spec pos hr h
    obtain ⟨l,tab,len,_⟩ := packed.ops
    exact ⟨⟨inp,prec,tab.count.trans_le len⟩,tm⟩
  apply build.bind
  rintro s ⟨inp,prec,len⟩
  apply (raw_query inp prec (rfl : s.nat 0 3 = _)).mono
  unfold time
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ len) _)) _

/-- Even if an inaccurate factor was built, the flag reports exactly
whether the answer in memory passes the mathematical residual test. -/
theorem verdict (pos : ∀ i, 0 < d i) (hr : 0 < r)
    (w : Incidence.Supply (n+1) ((m+n)*r)) :
    Hoare checkedSolve (checkInput G d rhs p r τ w)
      (fun t => Input G d rhs t ∧ ∃ y, Holds 6 y t ∧ (accepts t ↔ Pass G d rhs y τ))
      (bill n m r p (Incidence.outcome G d pos hr w) + checkTime n m) := by
  have solve : Hoare (Incidence.builder ;; program) (checkInput G d rhs p r τ w)
      (fun t => Input G d rhs t ∧ t.scalar 28 0 = τ)
      (bill n m r p (Incidence.outcome G d pos hr w)) := by
    intro s h
    obtain ⟨inp,cost⟩ := run_cost G pos hr w s h.1
    exact ⟨⟨inp,threshold h.2⟩,cost⟩
  apply solve.bind
  rintro u ⟨inp,target⟩
  let y : Vec n := fun i => u.scalar 6 i
  apply (check_spec inp (y := y) (fun _ => rfl) target).post
  exact fun _ out => ⟨out.1,y,out.2⟩

/-- Expected executed steps count failed and rejected runs as well. -/
theorem expected_checked (B : Incidence.Bins) (pos : ∀ i, 0 < d i) (hr : 0 < r)
    (mem : Incidence.Supply (n+1) ((m+n)*r) → Memory)
    (ok : ∀ w, checkInput G d rhs p r τ w (mem w)) :
    Incidence.trial B G d pos hr
      (fun w => ((RealRAM.run checkedSolve emptyEnv (mem w)).usage.steps : ℝ)) ≤
        (allowance n m r p : ℝ) + checkTime n m := by
  refine (Incidence.average_le B (Fin.succ_injective n) _ _ _
    (fun z => (checkTime n m : ℝ) + 1 * (bill n m r p z : ℝ)) ?_).trans ?_
  · intro w
    rw [one_mul,add_comm,← Nat.cast_add]
    exact Nat.cast_le.mpr (verdict G pos hr w _ (ok w)).2
  rw [affine,one_mul,add_comm]
  exact add_le_add (mean_bill G pos hr p) le_rfl

/-- On the unit-lower-bound systems used for stopped walks, acceptance
certifies absolute solution error, even outside the spectral event. -/
theorem accepted_error (box : SDD.Bounds d G.weight 1 D W) (hr : 0 < r)
    (edges : ∀ i, G.src i ≠ G.dst i) (pos : 0 ≤ τ)
    {w : Incidence.Supply (n+1) ((m+n)*r)} {s : Memory}
    (src : checkInput G d rhs p r τ w s) :
    let t := (RealRAM.run checkedSolve emptyEnv s).value
    accepts t → ∃ x y, Holds 6 y t ∧
      SDD.applyM (List.finRange n) (List.finRange m) G.src G.dst d G.weight x = rhs ∧
      Spectral.dot (List.finRange n) (y-x) (y-x) ≤ τ*τ ∧
      ∀ i, -τ ≤ y i - x i ∧ y i - x i ≤ τ := by
  intro t ok
  obtain ⟨_,y,out,iff⟩ := (verdict G box.pos hr w s src).1
  have graph : UniformCut.Graph (List.finRange n) (List.finRange m) G.src G.dst :=
    ⟨List.mem_finRange,List.mem_finRange,List.nodup_finRange _,List.nodup_finRange _,edges⟩
  let A := system G d
  let x := Matrix.mulVec A⁻¹ rhs
  have sol : SDD.applyM (List.finRange n) (List.finRange m) G.src G.dst d G.weight x = rhs := by
    rw [← mulVec_eq_applyM]
    change Matrix.mulVec A (Matrix.mulVec A⁻¹ rhs) = rhs
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A (sdd_isUnit G box),Matrix.one_mulVec]
  obtain ⟨err,coord,_⟩ := SDD.checked graph box sol pos (y := y) (iff.mp ok)
  exact ⟨x,y,out,sol,err,coord⟩

/-- One event covers all right-hand sides within the prescribed norm bound. -/
def Checked (d : Vec n) (p r limit : ℕ) (C τ : ℝ)
    (w : Incidence.Supply (n+1) ((m+n)*r)) :=
  ∀ rhs, Spectral.dot (List.finRange n) rhs rhs ≤ C^2 →
    Hoare checkedSolve (checkInput G d rhs p r τ w)
      (fun t => approximateOutput G d rhs ((2:ℝ)^p)⁻¹ t ∧ accepts t)
      (limit + checkTime n m)

theorem checked_of_solves (box : SDD.Bounds d G.weight L D W)
    (edges : ∀ i, G.src i ≠ G.dst i) (nn : 0 ≤ C) (pos : 0 ≤ τ)
    (prec : ((2:ℝ)^p)⁻¹ ≤ SDD.tolerance (List.finRange m) L D W C τ)
    {w : Incidence.Supply (n+1) ((m+n)*r)} (h : Solves G d p r limit w) :
    Checked G d p r limit C τ w := by
  have graph : UniformCut.Graph (List.finRange n) (List.finRange m) G.src G.dst :=
    ⟨List.mem_finRange,List.mem_finRange,List.nodup_finRange _,List.nodup_finRange _,edges⟩
  intro rhs size s src
  have run := h rhs s src.1
  obtain ⟨inp,y,out,approx⟩ := run.1
  have pass := SDD.passes_of_approx graph box size nn pos (by positivity) prec approx
  have verify := check_spec inp out (threshold src.2)
  obtain ⟨⟨keep,ans,iff⟩,tm⟩ := verify _ rfl
  exact ⟨⟨⟨keep,y,ans,approx⟩,iff.mpr pass⟩,Nat.add_le_add run.2 tm⟩

theorem checked_trial (B : Incidence.Bins) (box : SDD.Bounds d G.weight L D W)
    (edges : ∀ i, G.src i ≠ G.dst i) (nn : 0 ≤ C) (pos : 0 ≤ τ)
    (prec : ((2:ℝ)^p)⁻¹ ≤ SDD.tolerance (List.finRange m) L D W C τ) (hk : 0 < k) :
    Incidence.trial B G d box.pos (replication_pos n hk) (fun w =>
      failureIndicator (Checked G d p (replication n k) (trialLimit n m k p) C τ w)) ≤
        2 / (k:ℝ) := by
  exact (Incidence.failure_mono B G d box.pos (replication_pos n hk)
    (fun _ => checked_of_solves G box edges nn pos prec)).trans (sampled_trial G B box hk p)

end
end UniformCut.RAM

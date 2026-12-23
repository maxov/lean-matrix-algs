import Applications.Cut.Uniform.Solver.CheckedAlgorithm

/-! Verify accuracy before recentering. Acceptance and finishing within
a budget form a joint event, with no independence requirement. -/
namespace UniformCut.RAM
noncomputable section
open MatrixAlgorithms MatrixAlgorithms.SparseFactor GraphAlgorithms GraphAlgorithms.Elim
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open GraphAlgorithms.Elim.Incidence

variable {n m r k p limit w : ℕ} (G : GraphAlgorithms.Graph n m)
  {d rhs : Vec n} {L D W C τ : ℝ}

/-- Expected executed instructions include failures, rejections and halt. -/
theorem expected_checked (B : Bins) (pos : ∀ i, 0 < d i) (hr : 0 < r) (rhs : Vec n) (τ : ℝ)
    (hw : Cslib.WordRAM.logWidth 12 (Machine.scale n m r p) ≤ w) :
    ∃ steps : Supply (n+1) ((m+n)*r) → ℕ,
      (∀ u, Returns (Machine.request G d pos hr rhs p u) τ w (steps u)) ∧
      trial B G d pos hr (fun u => (steps u : ℝ)) ≤
        (allowance n m r p : ℝ) + Machine.overhead n m := by
  choose steps run cost using fun u => verdict (Machine.request G d pos hr rhs p u) τ hw
  refine ⟨steps,run,(average_le B (Fin.succ_injective n) _ _ _
    (fun z => (Machine.overhead n m : ℝ) + 1 * (bill n m r p z : ℝ)) ?_).trans ?_⟩
  · intro u
    rw [one_mul,add_comm,← Nat.cast_add]
    exact Nat.cast_le.mpr (cost u)
  rw [affine,one_mul,add_comm]
  exact add_le_add (mean_bill G pos hr p) le_rfl

/-- Accepted vectors have small absolute solution error even on bad tapes. -/
theorem accepted_error (box : SDD.Bounds d G.weight 1 D W) (hr : 0 < r)
    (edges : ∀ i, G.src i ≠ G.dst i) (pos : 0 ≤ τ)
    {u : Supply (n+1) ((m+n)*r)} {out : List ℝ}
    (src : certifies (Machine.request G d box.pos hr rhs p u,τ) (out,true)) :
    ∃ x y, out = List.ofFn y ∧
      SDD.applyM (List.finRange n) (List.finRange m) G.src G.dst d G.weight x = rhs ∧
      Spectral.dot (List.finRange n) (y-x) (y-x) ≤ τ*τ ∧
      ∀ i, -τ ≤ y i - x i ∧ y i - x i ≤ τ := by
  obtain ⟨y,out,iff,_⟩ := src
  have graph : UniformCut.Graph (List.finRange n) (List.finRange m) G.src G.dst :=
    ⟨List.mem_finRange,List.mem_finRange,List.nodup_finRange _,List.nodup_finRange _,edges⟩
  let A := system G d
  let x := Matrix.mulVec A⁻¹ rhs
  have sol : SDD.applyM (List.finRange n) (List.finRange m) G.src G.dst d G.weight x = rhs := by
    rw [← mulVec_eq_applyM]
    change Matrix.mulVec A (Matrix.mulVec A⁻¹ rhs) = rhs
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A (sdd_isUnit G box),Matrix.one_mulVec]
  obtain ⟨err,coord,_⟩ := SDD.checked graph box sol pos (y := y) (iff.mp rfl)
  exact ⟨x,y,out,sol,err,coord⟩

/-- One tape suffices for all right-hand sides within the norm bound. -/
def Checked (d : Vec n) (p r limit : ℕ) (C τ : ℝ)
    (u : Supply (n+1) ((m+n)*r)) :=
  ∃ (pos : ∀ i, 0 < d i) (hr : 0 < r), ∀ rhs, Spectral.dot (List.finRange n) rhs rhs ≤ C^2 →
    ∀ w, Cslib.WordRAM.logWidth 12 (Machine.scale n m r p) ≤ w →
      let b := Machine.request G d pos hr rhs p u
      ∃ y j, ExecutesSlice (M := real) w (Machine.checked.program 17)
        (.initList (.inl 0) (Machine.targetEnc.encode (b,τ)))
        (Refinement.checkedEnc.encode (List.ofFn y,true)) j ∧ j ≤ limit+Machine.overhead n m ∧
        Pass G d rhs y τ ∧ SDD.Approx (List.finRange n) (List.finRange m)
          G.src G.dst d G.weight rhs y ((2:ℝ)^p)⁻¹

theorem checked_of_solves (box : SDD.Bounds d G.weight L D W)
    (edges : ∀ i, G.src i ≠ G.dst i) (nn : 0 ≤ C) (pos : 0 ≤ τ)
    (prec : ((2:ℝ)^p)⁻¹ ≤ SDD.tolerance (List.finRange m) L D W C τ)
    {u : Supply (n+1) ((m+n)*r)} (h : Solves G d p r limit u) :
    Checked G d p r limit C τ u := by
  have graph : UniformCut.Graph (List.finRange n) (List.finRange m) G.src G.dst :=
    ⟨List.mem_finRange,List.mem_finRange,List.nodup_finRange _,List.nodup_finRange _,edges⟩
  obtain ⟨_,hr,good,cost,_⟩ := h
  refine ⟨box.pos,hr,?_⟩
  intro rhs size v hw b
  obtain ⟨j,⟨⟨l,flag⟩,⟨y,eq,iff,acc⟩,run⟩,le⟩ := verdict b τ hw
  have approx := acc box good
  have pass := SDD.passes_of_approx graph box size nn pos (by positivity) prec approx
  have bit : flag = true := iff.mpr pass
  change l = List.ofFn y at eq
  rw [bit,eq] at run
  exact ⟨y,j,run,le.trans (Nat.add_le_add_right cost _),pass,approx⟩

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

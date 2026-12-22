import GraphAlgorithms.Sampled.Online.Setup.Install
import GraphAlgorithms.Sampled.Online.Interpret

/-! Full flat programs with user-level parameters. Both enter at PC 0
and return a pointer through halt. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section

variable {n m w : ℕ} {G : Graph n m} {b : Vec n} {δ η ε : ℝ} {s : D}

def build : Flat.Block 24 := .seq (.cpu preludeCode) factor
def solver : Flat.Block 24 := .seq (.cpu preludeCode) solve

def start (G : Graph n m) (b : Vec n) (δ η ε : ℝ) : Flat.State 24 :=
  (0,MatrixAlgorithms.initial (raw G b δ η ε))

def addTime (t : ℕ) (plan : Plan) : Plan := ⟨t+plan.base,plan.perDraw⟩

def buildPlan (kind : Words.Source) (n m : ℕ) (δ η : ℝ) :=
  addTime (prefixTime n m δ η 1) (factorPlan (device kind n m δ η 1) n m (copies n δ η))

def queryPlan (kind : Words.Source) (n m : ℕ) (δ ε : ℝ) :=
  addTime (prefixTime n m δ (1/2) ε)
    (solvePlan (device kind n m δ (1/2) ε) n m (copies n δ (1/2)) (precision ε))

def risk (n m : ℕ) (δ η : ℝ) := hazard ((m+n)*copies n δ η) (exponent n δ)

theorem build_spec (G : Graph n m) (kind : Words.Source) (hn : 1 < n)
    (δ : ℝ) (he : 0 < η) (half : η ≤ 1/2) :
    let src := device kind n m δ η 1
    Verified G (pos n δ he) src (confidence n δ) η (risk n m δ η)
      (buildPlan kind n m δ η) build 7 0 (start G 0 δ η 1) (FactorRep src.width)
      (Triangular n src.width) (Approx G η src.width) := by
  let src := device kind n m δ η 1
  let r := copies n δ η
  have hr := pos n δ he
  obtain ⟨_,hw,space,fb,big⟩ := source_spec kind n m (precision 1) (exponent n δ) hr
  have fit : build.size < 2^src.width := lt_of_lt_of_le (by decide) big
  have place := Flat.Placed.top (s := src) build 7 fit
  have nn : 0 ≤ risk n m δ η := hazard_nn _ _
  apply as_matrices
  refine ⟨acc n δ he half,?_,fb,⟨_,Fallback.factor fb⟩,?_,?_⟩
  · apply Plan.contract _ nn (acc n δ he half)
    intro v H f nf ok
    obtain ⟨y,init,zy,_,data⟩ := prefix_spec (G := G) (b := 0) hn he zero_lt_one
      (covered kind hn m δ 1 he) rfl (initial_slice _)
    apply Tally.cpu place.left init
    apply construct (src := src) (G := G) (b := 0) (p := precision 1) hr zy data hw space place.right
    intro z F t out
    obtain ⟨valid,mem⟩ := returned (src := src) out.output
    rw [show 0+(Flat.Block.cpu preludeCode).size+factor.size = build.size by simp [build,Flat.Block.size]]
    apply Plan.finish _ nn _ (by omega) (build.halt 7 fit valid) (nf z)
      (ok z _ ⟨F,out.represents,Laplacian.encoded G hr (out.path (fun _ => le_rfl) hr) out.represents,mem⟩)
    simp only [Plan.time,buildPlan,addTime,factorPlan,work,src,device]
    omega
  · rintro z a ⟨F,_,_,out⟩; exact ⟨F,out⟩
  rintro z a ⟨F,h,_,out⟩ good
  exact ⟨F,out,Laplacian.factor_approx G h good⟩

theorem solver_spec (G : Graph n m) (b : Vec n) (kind : Words.Source) (hn : 1 < n)
    (δ : ℝ) (ep : 0 < ε) :
    let src := device kind n m δ (1/2) ε
    Verified G (pos n δ (by norm_num : (0:ℝ) < 1/2)) src (confidence n δ) (1/2) (risk n m δ (1/2))
      (queryPlan kind n m δ ε) solver 17 4 (start G b δ (1/2) ε)
      (SolveRep G b (precision ε) src.width) (HasAnswer n src.width) (GoodAnswer G b ε src.width) := by
  let src := device kind n m δ (1/2) ε
  let r := copies n δ (1/2)
  let a := Laplacian.problem G b (precision ε)
  have he : (0:ℝ) < 1/2 := by norm_num
  have hr := pos n δ he
  obtain ⟨hw,low,space,fb,big⟩ := source_spec kind n m (precision ε) (exponent n δ) hr
  have fit : solver.size < 2^src.width := lt_of_lt_of_le (by decide) big
  have place := Flat.Placed.top (s := src) solver 17 fit
  have nn : 0 ≤ risk n m δ (1/2) := hazard_nn _ _
  refine ⟨acc n δ he le_rfl,?_,fb,⟨_,Fallback.vector fb⟩,?_,?_⟩
  · apply Plan.contract _ nn (acc n δ he le_rfl)
    intro v H f nf ok
    obtain ⟨y,init,zy,_,data⟩ := prefix_spec (G := G) (b := b) hn he ep
      (covered kind hn m δ ε he) rfl (initial_slice _)
    apply Tally.cpu place.left init
    apply construct (src := src) (G := G) (b := b) (p := precision ε) hr zy data low space place.right.left
    intro z F t out
    obtain ⟨_,room,limit⟩ := fits_scale a r hw
    have safe : Refinement.room a F src.width :=
      ⟨room_of_cap (a := a) (r := r) (F := F) out.bound room,limit⟩
    obtain ⟨u,run,vec,_⟩ := Refinement.query_spec a F out.zero out.input out.packed safe
    obtain ⟨valid,mem⟩ := returned (src := src) vec
    apply Tally.cpu place.right.right (run.mono (cost_mono out.represents.length n m (precision ε)))
    rw [show 0+(Flat.Block.cpu preludeCode).size+factor.size+Refinement.query.size = solver.size by
      simp [solver,solve,Flat.Block.size,add_assoc]]
    apply Plan.finish _ nn _ (by omega) (solver.halt 17 fit valid) (nf z)
      (ok z _ ⟨F,out.represents,by
        obtain ⟨C,enc,_⟩ := Laplacian.encoded G hr (out.path (fun _ => le_rfl) hr) out.represents
        exact ⟨C,enc⟩,mem⟩)
    have eq : (queryPlan kind n m δ ε).time z =
        prefixTime n m δ (1/2) ε + (solvePlan src n m r (precision ε)).time z := by
      simp [Plan.time,queryPlan,addTime,add_assoc,r,src]
    rw [eq,solve_work]
    unfold r src device
    omega
  · rintro z a ⟨F,_,_,out⟩; exact ⟨_,out⟩
  rintro z a ⟨F,h,_,out⟩ good
  refine ⟨_,out,fun y hy => ?_⟩
  exact (Laplacian.answer_relative G b (precision ε) (Laplacian.factor_approx G h good) y hy).trans
    (mul_le_mul_of_nonneg_right (precision_le ep) (Real.sqrt_nonneg _))

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup

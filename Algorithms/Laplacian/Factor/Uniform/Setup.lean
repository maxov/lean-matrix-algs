import Algorithms.Laplacian.Execution.Setup.Plans
import Algorithms.Laplacian.Factor.Uniform.Verified

/-! Execute the uniform factorization starting from user parameters. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section

variable {n m w : ℕ} {G : Graph n m} {b : Vec n} {δ η ε : ℝ} {s : D}

def build : Flat.Block 24 := .seq (.cpu preludeCode) factor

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

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup

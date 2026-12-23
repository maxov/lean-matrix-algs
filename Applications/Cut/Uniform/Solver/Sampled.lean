import Algorithms.Laplacian.Variants.Shifted.Work
import Applications.Cut.Uniform.Solver.Sparse

/-! Refinement from the supplied tickets. The perturbation identity and
the approximation condition refer to the same path as the execution. -/
namespace UniformCut.RAM
noncomputable section
open MatrixAlgorithms MatrixAlgorithms.SparseFactor GraphAlgorithms GraphAlgorithms.Elim
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open GraphAlgorithms.Elim.Incidence

open GraphAlgorithms.Schur
variable {n m r : ℕ} (G : GraphAlgorithms.Graph n m) {d : Vec n} {L D W : ℝ}

theorem sampled_query
    (box : SDD.Bounds d G.weight L D W) (hr : 0 < r) {z : Store (n+1)}
    (path : Path (active n) (GraphAlgorithms.Elim.setup G d box.pos r hr) z) :
    ∃ E : Mat n, (z.ops.filterMap GraphAlgorithms.Elim.project).length ≤ z.draws ∧
      (∀ x, quad (system G d + E)
         (MatrixAlgorithms.SparseFactor.run (transposed (z.ops.filterMap GraphAlgorithms.Elim.project)) x) =
        diagEnergy (fun i => z.diag i.succ) x) ∧
      (Small (system G d) E → ∃ F : Factor n, F.ops = z.ops.filterMap GraphAlgorithms.Elim.project ∧
        (∀ i, F.pivot i = 2 * z.diag i.succ) ∧ ∀ (rhs : Vec n) (p w : ℕ),
        Cslib.WordRAM.logWidth 8 (Refinement.volume n m F.ops.length p) ≤ w →
        let a := Machine.systemInput G d rhs p
        ∃ y j, ExecutesSlice (M := real) w (Refinement.query.program 17)
          (.initList (.inl 0) (Refinement.supplied.encode ⟨a,F.raw⟩)) (vectorEnc.encode (List.ofFn y)) j ∧
          j ≤ Refinement.cost n m F.ops.length p+1 ∧
          SDD.Approx (List.finRange n) (List.finRange m) G.src G.dst d G.weight rhs y ((2:ℝ)^p)⁻¹) := by
  obtain ⟨E,sz,eq,good⟩ := path.factor G d box.pos
  refine ⟨E,sz,eq,fun h => ?_⟩
  obtain ⟨F,ops,piv,g⟩ := good h
  exact ⟨F,ops,piv,fun rhs p _ => sparse_query G box rhs F g p⟩

theorem accurate_answer {b : Machine.Request}
    (box : SDD.Bounds b.x b.G.weight L D W) (good : Accurate (system b.G b.x) b.trace)
    {F : Raw b.n b.n} (ok : Machine.Represents b.trace F) :
    SDD.Approx (List.finRange b.n) (List.finRange b.m) b.G.src b.G.dst b.x b.G.weight
      b.b (Refinement.answer b.toProblem F) ((2:ℝ)^b.bits)⁻¹ := by
  obtain ⟨_,_,eq,h⟩ := (outcome_path b.G b.x b.pos b.positive b.supply).factor b.G b.x b.pos
  obtain ⟨_,ops,piv,g⟩ := h ((accurate_iff eq).mp good)
  obtain ⟨A,rfl,valid,_⟩ := ok.good ops piv g
  rw [Refinement.answer_eq]
  exact factor_approx _ box _ _ valid _

def queryTime (n m z p : ℕ) := Refinement.cost n m z p + 1

def bill (n m r p : ℕ) (z : Store (n+1)) :=
  Machine.budget n m r z + queryTime n m z.draws p

def Solved (b : Machine.Request) (limit : ℕ) :=
  ∀ w, Cslib.WordRAM.logWidth 12 (Machine.solveSize b) ≤ w →
    ∃ y j, ExecutesSlice (M := real) w (Machine.solve.program 17)
      (.initList (.inl 0) (Machine.enc.encode b)) (vectorEnc.encode (List.ofFn y)) j ∧
      j ≤ limit ∧ SDD.Approx (List.finRange b.n) (List.finRange b.m) b.G.src b.G.dst b.x
        b.G.weight b.b y ((2:ℝ)^b.bits)⁻¹

theorem sampled_solve (box : SDD.Bounds d G.weight L D W) (hr : 0 < r)
    (u : Supply (n+1) ((m+n)*r)) (rhs : Vec n) (p : ℕ) :
    let z := outcome G d box.pos hr u
    ∃ E : Mat n,
      (∀ x, quad (system G d + E) (MatrixAlgorithms.SparseFactor.run
        (transposed (z.ops.filterMap GraphAlgorithms.Elim.project)) x)
        = diagEnergy (fun i => z.diag i.succ) x) ∧
      (Small (system G d) E →
        Solved (Machine.request G d box.pos hr rhs p u) (bill n m r p z)) := by
  obtain ⟨E,_,eq,_⟩ := (outcome_path G d box.pos hr u).factor G d box.pos
  refine ⟨E,eq,?_⟩
  intro small w hw
  let b := Machine.request G d box.pos hr rhs p u
  obtain ⟨F,j,ok,run,cost⟩ := Machine.solve_execute b hw
  exact ⟨_,_,run,cost,accurate_answer (b := b) box ((accurate_iff eq).mpr small) ok⟩

theorem sampled_work : UniformSearchComputableInOLogWord Machine.enc vectorEnc
    (fun b => (∃ L D W, SDD.Bounds b.x b.G.weight L D W) ∧ Accurate (system b.G b.x) b.trace)
    (fun b => ApproxAnswer b.toProblem) Machine.solveSize Machine.workBound := by
  apply Machine.solve_work
  rintro b ⟨⟨_,_,_,box⟩,good⟩ F ok
  exact ⟨_,rfl,accurate_answer (b := b) box good ok⟩

end
end UniformCut.RAM

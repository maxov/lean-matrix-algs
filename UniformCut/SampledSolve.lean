import GraphAlgorithms.Banked.IncidenceInput
import UniformCut.SparseSolve

/-! The randomized construction feeds the existing shifted-system query.
The combined program starts with the original graph, shifts and tickets.
Its accuracy remains conditional on the accumulated spectral error. -/
namespace UniformCut.RAM
noncomputable section
open RealRAM MatrixAlgorithms.SparseFactor RealRAM.Elim GraphAlgorithms.Schur

theorem sampled_query {n m r : ℕ} (G : RealRAM.Graph n m) {d : Vec n} {L D W : ℝ}
    (box : SDD.Bounds d G.weight L D W) (hr : 0 < r) {z : Store (n+1)}
    (path : Path (active n) (Elim.setup G d box.pos r hr) z) :
    ∃ E : Mat n, (z.ops.filterMap Elim.project).length ≤ z.draws ∧
      (∀ x, quad (system G d + E)
         (MatrixAlgorithms.SparseFactor.run (transposed (z.ops.filterMap Elim.project)) x) =
        diagEnergy (fun i => z.diag i.succ) x) ∧
      (Small (system G d) E → ∃ F : Factor n, F.ops = z.ops.filterMap Elim.project ∧
        (∀ i, F.pivot i = 2 * z.diag i.succ) ∧ ∀ (rhs : Vec n) (p : ℕ),
        Hoare program (fun s => Input G d rhs s ∧ Stored F s ∧ s.nat 0 2 = p)
          (fun t => Stored F t ∧ approximateOutput G d rhs ((2:ℝ)^p)⁻¹ t)
          (time n m F.ops.length p)) := by
  obtain ⟨E,sz,eq,good⟩ := path.factor G d box.pos
  refine ⟨E,sz,eq,fun h => ?_⟩
  obtain ⟨F,ops,piv,g⟩ := good h
  exact ⟨F,ops,piv,fun rhs => sparse_query G box rhs F g⟩

/-- Compose construction and query on one memory, with no factor supplied
by the caller. The perturbation identity ties the condition to this tape. -/
theorem sampled_solve {n m r : ℕ} (G : RealRAM.Graph n m) {d : Vec n} {L D W : ℝ}
    (box : SDD.Bounds d G.weight L D W) (hr : 0 < r)
    (w : Incidence.Supply (n+1) ((m+n)*r)) (rhs : Vec n) (p : ℕ) :
    let z := Incidence.outcome G d box.pos hr w
    ∃ E : Mat n,
      (∀ x, quad (system G d + E) (MatrixAlgorithms.SparseFactor.run (transposed (z.ops.filterMap Elim.project)) x)
        = diagEnergy (fun i => z.diag i.succ) x) ∧
      (Small (system G d) E →
        Hoare (Incidence.builder ;; program) (Incidence.Source G d rhs p r w)
          (approximateOutput G d rhs ((2:ℝ)^p)⁻¹)
          (Incidence.budget n m r z + time n m z.draws p)) := by
  let z := Incidence.outcome G d box.pos hr w
  have path := Incidence.outcome_path G d box.pos hr w
  obtain ⟨E,_,identity,good⟩ := path.factor G d box.pos
  refine ⟨E,identity,fun small => ?_⟩
  obtain ⟨F,ops,piv,g⟩ := good small
  apply build_and_query G box rhs
  intro s h
  obtain ⟨_,inp,prec,packed,tm⟩ := Incidence.builder_spec box.pos hr h
  exact ⟨⟨inp,prec,packed.good ops piv g⟩,tm⟩

end
end UniformCut.RAM

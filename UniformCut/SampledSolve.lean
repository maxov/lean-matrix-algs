import GraphAlgorithms.Banked.IncidenceInput
import UniformCut.SparseSolve

/-! The randomized construction feeds the existing shifted-system query.
The combined program starts with the original graph, shifts and tickets.
Its accuracy remains conditional on the accumulated spectral error. -/
namespace UniformCut.RAM
noncomputable section
open RealRAM MatrixAlgorithms.SparseFactor GraphAlgorithms.Elim GraphAlgorithms.Schur

variable {n m : ℕ} (G : RealRAM.Graph n m) {d : Vec n} {L D W : ℝ}

def approximateOutput (d rhs : Vec n) (ε : ℝ) : Assertion := fun t =>
  Input G d rhs t ∧ ∃ y, Holds 6 y t ∧
    SDD.Approx (List.finRange n) (List.finRange m) G.src G.dst d G.weight rhs y ε

/-- Given a good factor, all calls use one uniform deterministic program.
The factor and the input survive for future right-hand sides. -/
private theorem query_on_banks (box : SDD.Bounds d G.weight L D W) (rhs : Vec n)
    (F : Factor n) (good : Good F (system G d)) (p : ℕ) :
    Hoare program (fun s => Input G d rhs s ∧ Stored F s ∧ s.nat 0 2 = p)
      (fun t => Stored F t ∧ approximateOutput G d rhs ((2:ℝ)^p)⁻¹ t)
      (time n m F.ops.length p) := by
  apply (program_spec G d rhs F p).post
  exact fun _ h => ⟨h.2.1, h.1, _, h.2.2, factor_approx G box rhs F good p⟩

/-- Compose any successful factor builder with the query program. The list
can vary by execution. Its length and construction time are both charged. -/
theorem sampled_on_banks (box : SDD.Bounds d G.weight L D W) (rhs : Vec n)
    (build : Extended 0) (initial : Assertion) (setup q p : ℕ)
    (builder : Hoare build initial (fun t => Input G d rhs t ∧ t.nat 0 2 = p ∧
      ∃ F, Stored F t ∧ Good F (system G d) ∧ F.ops.length ≤ q) setup) :
    Hoare (build ;; program) initial (approximateOutput G d rhs ((2:ℝ)^p)⁻¹)
      (setup + time n m q p) := by
  apply builder.bind
  rintro t ⟨h,hp,F,stored,good,len⟩
  apply (query_on_banks G box rhs F good p).weaken _ (fun _ ht => ht.2)
  · unfold time
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  · rintro u rfl
    exact ⟨h,stored,hp⟩

theorem sampled_query {n m r : ℕ} (G : RealRAM.Graph n m) {d : Vec n} {L D W : ℝ}
    (box : SDD.Bounds d G.weight L D W) (hr : 0 < r) {z : Store (n+1)}
    (path : Path (active n) (GraphAlgorithms.Elim.setup G d box.pos r hr) z) :
    ∃ E : Mat n, (z.ops.filterMap GraphAlgorithms.Elim.project).length ≤ z.draws ∧
      (∀ x, quad (system G d + E)
         (MatrixAlgorithms.SparseFactor.run (transposed (z.ops.filterMap GraphAlgorithms.Elim.project)) x) =
        diagEnergy (fun i => z.diag i.succ) x) ∧
      (Small (system G d) E → ∃ F : Factor n, F.ops = z.ops.filterMap GraphAlgorithms.Elim.project ∧
        (∀ i, F.pivot i = 2 * z.diag i.succ) ∧ ∀ (rhs : Vec n) (p : ℕ),
        Hoare program (fun s => Input G d rhs s ∧ Stored F s ∧ s.nat 0 2 = p)
          (fun t => Stored F t ∧ approximateOutput G d rhs ((2:ℝ)^p)⁻¹ t)
          (time n m F.ops.length p)) := by
  obtain ⟨E,sz,eq,good⟩ := path.factor G d box.pos
  refine ⟨E,sz,eq,fun h => ?_⟩
  obtain ⟨F,ops,piv,g⟩ := good h
  exact ⟨F,ops,piv,fun rhs => query_on_banks G box rhs F g⟩

/-- Compose construction and query on one memory, with no factor supplied
by the caller. The perturbation identity ties the condition to this tape. -/
theorem sampled_solve {n m r : ℕ} (G : RealRAM.Graph n m) {d : Vec n} {L D W : ℝ}
    (box : SDD.Bounds d G.weight L D W) (hr : 0 < r)
    (w : Incidence.Supply (n+1) ((m+n)*r)) (rhs : Vec n) (p : ℕ) :
    let z := Incidence.outcome G d box.pos hr w
    ∃ E : Mat n,
      (∀ x, quad (system G d + E) (MatrixAlgorithms.SparseFactor.run (transposed (z.ops.filterMap GraphAlgorithms.Elim.project)) x)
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
  apply sampled_on_banks G box rhs
  intro s h
  obtain ⟨_,inp,prec,packed,tm⟩ := Incidence.builder_spec box.pos hr h
  exact ⟨⟨inp,prec,packed.good ops piv g⟩,tm⟩

end
end UniformCut.RAM

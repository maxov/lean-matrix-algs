import GraphAlgorithms.Banked.IncidenceMeasured
import GraphAlgorithms.LogarithmicSplit

namespace GraphAlgorithms.Elim.Incidence
open RealRAM
noncomputable section
open Finset GraphAlgorithms.Schur MatrixAlgorithms.SparseFactor
variable {n m r k : ℕ} (B : Bins) (G : Graph n m) (d : Vec n)
  (pos : ∀ i, 0 < d i) (hr : 0 < r)

def Built (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i) (hr : 0 < r)
    (w : Supply (n+1) ((m+n)*r)) : Prop :=
  let z := outcome G d pos hr w
  ∀ (b : Vec n) (p : ℕ), Hoare builder (Source G d b p r w)
    (fun t => Input G d b t ∧ t.nat 0 2 = p ∧
      ∃ F, Stored F t ∧ Good F (system G d) ∧ F.ops.length ≤ z.draws) (budget n m r z)

theorem built_of_accurate (w : Supply (n+1) ((m+n)*r))
    (accurate : Accurate (system G d) (outcome G d pos hr w)) :
    Built G d pos hr w := by
  have path := outcome_path G d pos hr w
  obtain ⟨E,_,eq,good⟩ := path.factor G d pos
  obtain ⟨F,ops,piv,g⟩ := good ((accurate_iff eq).mp accurate)
  intro b p s src
  obtain ⟨_,inp,prec,out,tm⟩ := builder_spec pos hr src
  exact ⟨⟨inp,prec,out.good ops piv g⟩,tm⟩

theorem builder_failure :
    trial B G d pos hr (fun w => failureIndicator (Built G d pos hr w)) ≤ risk n r := by
  refine (average_le B (Fin.succ_injective n) _ _ _ (fun z => failureIndicator (Accurate (system G d) z))
    ?_).trans (spectral_failure G d pos hr)
  intro w
  change failureIndicator _ ≤ failureIndicator (Accurate (system G d) (outcome G d pos hr w))
  unfold failureIndicator
  split_ifs with b h h
  · exact le_rfl
  · exact zero_le_one
  · exact (b (built_of_accurate G d pos hr w h)).elim
  exact le_rfl

theorem log_builder (B : Bins) (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i)
    (hr : 0 < r) (hk : 0 < k) (copies : logCopies n k ≤ r) :
    trial B G d pos hr (fun w => failureIndicator (Built G d pos hr w)) ≤ 1 / (k:ℝ) := by
  refine (failure_mono B G d pos hr (built_of_accurate G d pos hr)).trans ?_
  rw [trial_law B G d pos hr (fun z => failureIndicator (Accurate (system G d) z))]
  exact log_spectral G d pos hr hk copies

end
end GraphAlgorithms.Elim.Incidence

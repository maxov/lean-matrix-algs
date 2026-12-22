import Algorithms.Laplacian.Factor.Storage.Measured
import Algorithms.Laplacian.Elimination.Theory.LogarithmicSplit

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

open MatrixAlgorithms.SparseFactor
variable {n m r k w : ℕ} (B : Bins)
  (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i) (hr : 0 < r)

open GraphAlgorithms.Schur

def systemInput (G : Graph n m) (d b : Vec n) (p : ℕ) : Refinement.Problem :=
  ⟨⟨⟨n,m,G,d⟩,b⟩,p⟩

def Built (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i) (hr : 0 < r)
    (u : Supply (n+1) ((m+n)*r)) : Prop :=
  let z := outcome G d pos hr u
  ∀ (b : Vec n) (p w : ℕ) (s : D), let a := systemInput G d b p
    Source a r u w s → ∃ t, ∃ F : Factor n, ExecWithin w builder s t (budget n m r z) ∧
      t.regs 0 = .inl 0 ∧ OutputsSlice t.mem 0 (Refinement.enc.encode a) ∧
      OutputsSlice t.mem (Refinement.cache a) (Refinement.packed a F.raw) ∧
      F.ops.length ≤ z.draws ∧ Good F (system G d)

theorem built_of_accurate (u : Supply (n+1) ((m+n)*r))
    (accurate : Accurate (system G d) (outcome G d pos hr u)) :
    Built G d pos hr u := by
  obtain ⟨E,_,eq,good⟩ := (outcome_path G d pos hr u).factor G d pos
  obtain ⟨F,ops,piv,g⟩ := good ((accurate_iff eq).mp accurate)
  intro b p w s a src
  obtain ⟨t,f,run,out,_,sys,stored,_,zero⟩ := builder_spec pos hr src
  obtain ⟨L,raw,ok,sz⟩ := out.good ops piv g
  exact ⟨_,L,run,zero,sys,raw.symm ▸ stored,sz,ok⟩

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
end GraphAlgorithms.Elim.Incidence.Machine

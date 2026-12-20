import GraphAlgorithms.Banked.CliqueRAM
import GraphAlgorithms.RandomElimination
import GraphAlgorithms.Banked.QuantileLaw

/-! Relate the measured clique kernel to the random elimination process.
Only the batch calls are priced here. Star access, graph mutation, vertex
selection and tape generation are separate obligations. -/
namespace GraphAlgorithms.Elim
open RealRAM
noncomputable section
open Finset GraphAlgorithms.Schur Quantile MatrixAlgorithms.SparseFactor
variable {n m : ℕ} {V : Finset (Fin n)} {s z : Store n}

def request (L : Bag n) (k : Fin n) (u v : Vec (degree L k))
    (hu : ∀ i, u i ∈ Set.Ico 0 1) (hv : ∀ i, v i ∈ Set.Ico 0 1) : RAM.Star n :=
  ⟨⟨_,weights L k,u,v,weights_pos L k,hu,hv⟩,endpoint L k⟩

/-- Every input tape produces a legal successor. The actual RAM output
cells hold all the new copies used by this very step. -/
theorem Valid.ram_step {A E : Mat n} {l : List (Fin n)} (h : Valid A l s E)
    (k : Fin n) (u v : Vec (degree s.edges k))
    (hu : ∀ i, u i ∈ Set.Ico 0 1) (hv : ∀ i, v i ∈ Set.Ico 0 1)
    (mem : Memory) (hs : (RAM.Source n).holds (request s.edges k u v hu hv) mem) :
    let r := RealRAM.run RAM.program emptyEnv mem
    let t := (request s.edges k u v hu hv).input.pairs
    Valid A (k::l) (s.step k t) (E + s.delta k t) ∧
      (∀ i : Fin (degree s.edges k), RAM.Cell r.value i (draw s.edges k (t i))) ∧
      s.batchBudget + r.usage.steps ≤ (s.step k t).batchBudget ∧
      r.usage.peakNat ≤ max n (peak (degree s.edges k)) := by
  obtain ⟨out,tm,pk⟩ := RAM.measured_batch _ mem hs
  exact ⟨h.next k _,out.2,Nat.add_le_add_left tm _,pk⟩

open MeasureTheory in
theorem ram_update_mean (L : Bag n) (k : Fin n) (x : Vec n)
    (init : Input → Memory) (ok : ∀ a, inputs.holds a (init a)) :
    (∑ t, ((volume.prod volume)
        (event (weights L k) (weights_pos L k) init t)).toReal *
        (graph (update L k t)).energy x) = quad (schur (graph L).lap k) x := by
  simp_rw [law _ _ _ ok]
  exact update_mean _ _ _

end
end GraphAlgorithms.Elim

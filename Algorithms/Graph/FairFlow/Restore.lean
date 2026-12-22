import Algorithms.Graph.FairFlow.Theory.Restore
import Algorithms.Graph.FairFlow.Compress
import Algorithms.Matrix.Indexed.ScaledScatter

/-! Recover a flow in the original edge order from any numbering of the
surviving edges. The index vector and compact flow use the same numbering. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open MatrixAlgorithms MatrixAlgorithms.Indexed Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype E] (G : Network V E)
  (o : Fin (Fintype.card ↥(live G.cap)) ≃ ↥(live G.cap)) (f : ↥(live G.cap) → ℝ)

def restoreInput : Updates :=
  ⟨_,_,fun i => Fintype.equivFin E (o i).val, f ∘ o⟩

theorem restore_result :
    scaledResult (G.restoreInput o f,G.unitCap) = List.ofFn (COO.flatten (G.restore f)) := by
  apply congrArg List.ofFn
  funext j
  obtain ⟨e,rfl⟩ := (Fintype.equivFin E).surjective j
  rw [COO.flatten_at,Kernel.scattered]
  simp only [restoreInput,Updates.rescale,Pi.zero_apply,zero_add,Pi.smul_apply,smul_eq_mul,
    Function.comp_apply]
  by_cases m : e ∈ live G.cap
  · let i : ↥(live G.cap) := ⟨e,m⟩
    rw [sum_eq_single (o.symm i)]
    · simp [restore,pad,m,i,mul_comm]
    · intro j _ ne
      apply ite_eq_right
      intro eq
      exact ne (o.eq_symm_apply.mpr (Subtype.ext ((Fintype.equivFin E).injective eq.symm)))
    simp
  rw [sum_eq_zero]
  · simp [restore,pad,m]
  intro i _
  apply ite_eq_right
  intro h
  have eq := (Fintype.equivFin E).injective h
  exact m (eq.symm ▸ (o i).property)

def RestoreRun :=
  let n := Fintype.card E
  let k := Fintype.card ↥(live G.cap)
  let w := Cslib.WordRAM.logWidth 8 n
  let xs := scaledEnc.encode (G.restoreInput o f,G.unitCap)
  let ys := vectorEnc.encode (List.ofFn (COO.flatten (G.restore f)))
  InputFits w xs ∧ ∃ j, ExecutesSlice w (scaledScatter.program 5) (.initList (.inl 0) xs) ys j ∧
    j ≤ 4*n+19*k+31

theorem restore_run : G.RestoreRun o f := by
  let w := Cslib.WordRAM.logWidth 8 (Fintype.card E)
  obtain ⟨wide,room⟩ := space_of_width (le_refl w)
  have size : Fintype.card ↥(live G.cap) ≤ Fintype.card E :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  have enough : dest (G.restoreInput o f) + (G.restoreInput o f).n < 2^w := by
    simp only [restoreInput,dest]; omega
  have fit := scaled_fits (G.restoreInput o f) G.unitCap (by omega : (G.restoreInput o f).n < 2^w)
    (by omega)
  refine ⟨fit,?_⟩
  rw [← G.restore_result o f]
  exact scaledScatter_time.executesSlice (a := (G.restoreInput o f,G.unitCap))
    ⟨⟨wide,fit,rfl⟩,enough⟩
    ((by decide : scaledScatter.size < 2^8).trans_le (Nat.pow_le_pow_right (by decide) wide))

theorem restore_live [DecidableEq E] : G.RestoreRun G.liveOrder f := G.restore_run _ f

end GraphAlgorithms.Congestion.Network

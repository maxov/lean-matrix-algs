import Applications.Cut.Uniform.SparseTests.Theory.Layout
import Algorithms.Matrix.Indexed.WeightedScatter

/-! The client supplies keys and increments. Exact execution charges
one initialization per destination and one update per stream entry,
even for repeated destinations and zero increments. -/
namespace UniformCut.SparseTests
open CutCertificate MatrixAlgorithms MatrixAlgorithms.Indexed MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {A B : Type} {n w : ℕ} (encode : B ≃ Fin n) (xs : List A) (key : A → B) (amount : A → ℝ)

/-- Describe the required arrays. Evaluating key or amount on raw
records is outside the accumulation kernel. -/
def updates : Updates :=
  ⟨xs.length,n,encode ∘ key ∘ xs.get,amount ∘ xs.get⟩

variable [DecidableEq B]

theorem updates_eq :
    Indexed.result (updates encode xs key amount) =
      List.ofFn ((scatter xs key amount).1 ∘ encode.symm) := by
  apply congrArg List.ofFn
  funext j
  rw [Function.comp_apply,scatter_spec,total_get]
  simp [scattered,updates,Equiv.symm_apply_eq]

/-- A reusable call with arbitrary register and trailing memory contents.
Only the destination vector changes. The header already contains n. -/
def scatterRAM : Block := .seq (.op (.const 0 (.word 0))) weighted

theorem scatterRAM_spec {s : D}
    (stored : OutputsSlice s.mem 0 (updatesEnc.encode (updates encode xs key amount)))
    (room : dest (updates encode xs key amount) + n < 2^w) :
    ∃ t, Exec w scatterRAM s t (4*n+11*(scatter xs key amount).2+18) ∧
      slice 5 vectorEnc w (List.ofFn ((scatter xs key amount).1 ∘ encode.symm)) t ∧
      Outside s t (dest (updates encode xs key amount)) n := by
  have zero := exec_word (s := s) (dst := 0) (Nat.two_pow_pos w)
  obtain ⟨t,run,out,rest⟩ := weighted_spec (updates encode xs key amount)
    (s := s.set 0 (.inl 0)) rfl stored room
  rw [updates_eq] at out
  rw [scatter_cost,show 4*n+11*xs.length+18 = 1+(4*n+11*xs.length+17) by omega]
  exact ⟨_,zero.seq run,out,fun i hi => rest i hi⟩

/-- Initial registers are zero in a standalone execution. The final
instruction is the halt that returns the complete length-prefixed vector. -/
theorem scatterRAM_time (wide : 8 ≤ w)
    (room : dest (updates encode xs key amount)+n < 2^w) :
    ExecutesSlice (M := real) w (weighted.program 5)
      (.initList (.inl 0) (updatesEnc.encode (updates encode xs key amount)))
      (vectorEnc.encode (List.ofFn ((scatter xs key amount).1 ∘ encode.symm)))
      (4*n+11*(scatter xs key amount).2+18) := by
  obtain ⟨_,run,out,_⟩ := weighted_spec (updates encode xs key amount)
    rfl (initial_slice _) room
  rw [updates_eq] at out
  rw [scatter_cost]
  exact out.halt run ((by decide : weighted.size < 2^8).trans_le (Nat.pow_le_pow_right (by decide) wide))

variable {E I : Type} [DecidableEq E] [DecidableEq I]

/-- Sum the instruction counts of the separate capacity, price and score
calls. This excludes generating the streams and the outer controller. -/
theorem accumulation_time (stream : List ((E ⊕ I) × E)) (u : E → ℝ)
    (p : ℕ → E ⊕ I → ℝ) (z : ℕ → E → ℝ) (calls fast tests edges : ℕ) :
    (4*tests+11*stream.length+18) + calls*(4*edges+11*stream.length+18) +
        fast*(4*tests+11*stream.length+18) =
      11*writes stream u p z calls fast + (1+fast)*(4*tests+18) + calls*(4*edges+18) := by
  rw [writes_eq]
  ring

end
end UniformCut.SparseTests

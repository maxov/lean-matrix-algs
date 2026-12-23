import Algorithms.Matrix.Vector.Normalize
import Applications.Cut.Uniform.SparseTests.RAM.PriceWork
import Applications.Cut.Uniform.Experiment.Theory.MatchTurn

namespace UniformCut.SparseTests.RAM
open MatrixAlgorithms MatrixAlgorithms.Kernel Matrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n m z w o : ℕ} {s t : D}

def priceFromWeights : Block := .seq Vector.normalize price

theorem price_from_weights {a : Stream n m z} {x : Vec n}
    (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (vectorEnc.encode (List.ofFn x) ++ a.raw)) (wide : 8 ≤ w)
    (room : last (n+1) n m z+1+m < 2^w) :
    ∃ t, ExecWithin w priceFromWeights s t (18*n+13*m+48*z+70) ∧
      slice 21 vectorEnc w (List.ofFn (a.price (Vector.normalized x))) t := by
  obtain ⟨vec,raw⟩ := MatrixAlgorithms.split input
  have size := room
  unfold last dest cols rows at size
  obtain ⟨d,pass,zero',v,mem⟩ := Vector.normalize_spec zero vec wide (by omega)
  obtain ⟨t,run,out⟩ := price_spec (a := a) (x := Vector.normalized x) zero'
    (joinSlices v (by
      rw [vector_length]
      rw [vector_length] at raw
      exact keepSlice raw (fun _ _ => mem _ (by omega)))) room
  exact ⟨_,(pass.seq run.within).mono (by omega),out⟩

theorem distribution_work : UniformComputableInOLogWord enc vectorEnc
    (fun b => List.ofFn (b.a.price (Vector.normalized b.x))) Request.size (· + 1) := by
  have spec : Realizes priceFromWeights (fun w b s => s.regs 0 = .inl 0 ∧
      OutputsSlice s.mem 0 (enc.encode b) ∧ 8 ≤ w ∧ last (b.n+1) b.n b.m b.z+1+b.m < 2^w)
      (slice 21 vectorEnc) (fun b => List.ofFn (b.a.price (Vector.normalized b.x)))
      (fun b => 18*b.n+13*b.m+48*b.z+70) (fun s t => t.regs 0 = s.regs 0) := by
    rintro w b s ⟨zero,input,wide,fit⟩
    obtain ⟨t,run,out⟩ := price_from_weights (a := b.a) (x := b.x) zero input wide fit
    refine ⟨_,run,out,Frame.reg_of_untouched run 0 ?_⟩
    have ok : priceFromWeights.ops.all (fun o => decide (Frame.destination o ≠ some 0)) := by decide
    exact fun o ho => of_decide_eq_true (List.all_eq_true.mp ok o ho)
  apply spec.work (k := 8) (c := 71) (by decide) (by decide) (by decide)
  · intro b w hw _
    have ⟨wide,fit⟩ := space_of_width hw
    unfold Request.size at fit
    exact ⟨rfl,initial_slice _,wide,by unfold last dest cols rows; omega⟩
  intro b; unfold Request.size; omega

open RealCut CutCertificate
variable {q : ℕ}

theorem pack_normalized (x : Fin m ⊕ Fin q → ℝ) :
    Vector.normalized (pack x) = pack (fun i => x i /
      total (RealCut.tests (List.finRange m) (List.finRange q)) x) := by
  have den : ∑ j, pack x j = total (RealCut.tests (List.finRange m) (List.finRange q)) x := by
    rw [RealCut.tests,total_append,total_map,total_map,total_finRange,total_finRange]
    exact ((finSumFinEquiv.symm.sum_comp x).trans (Fintype.sum_sum_type x))
  funext i
  rw [Vector.normalized,den]
  rfl

end
end UniformCut.SparseTests.RAM

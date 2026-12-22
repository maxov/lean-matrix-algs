import Algorithms.Machine.Compilation.RAM.ScalarCode

/-! On every successful evaluation, reading the relevant components
and applying the unary routines gives exactly the Frontier value. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

open Cell

theorem word_eq {x : Cell} {n : ℕ} (h : val x = .inl n) : x.2.1 = n := by
  unfold val at h
  split at h
  · contradiction
  exact Sum.inl.inj h

theorem field_eq {x : Cell} {q : ℚ} (h : val x = .inr q) : Q.val x.2.2 = q := by
  unfold val at h
  split at h
  · exact Sum.inr.inj h
  contradiction

theorem scalar_eq (o : Operation) (x : Fin o.arity → Cell) {v : ℕ ⊕ ℚ}
    (h : evalOp o (val ∘ x) = some v) :
    val (scalar o (x (first o)) (x (second o))) = v := by
  cases o <;> simp only [evalOp,Function.comp_apply] at h
  all_goals
    split at h <;> try contradiction
    try split at h <;> try contradiction
    cases h
    simp only [scalar,val_word,val_field,Q.add_val,Q.neg_val,Q.mul_val,Q.inv_val,
      Q.ofNat_val,div_eq_mul_inv,sub_eq_add_neg]
    congr 2 <;> first | exact word_eq (by assumption) | exact field_eq (by assumption) |
      (congr 1; exact field_eq (by assumption))

end
end BitComplexity.Wire.RAM

import Algorithms.Solvers.SDP.Binary.Equations

/-! Price the original-coordinate inequalities before substitution.
Bounds on the reduced coordinates alone would allow extra solutions. -/
namespace MatrixAlgorithms.SDP.Equations.Binary
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM SDP.Binary
open scoped RatTable

private def scalar (x : ℚ) : RatTable := RowTable.tabulate 1 1 fun _ _ => x

private theorem scalar_eq (x : ℚ) :
    scalar x = RowTable.ofMatrix (Matrix.of fun (_ _ : Fin 1) => x) :=
  Rational.Binary.tabulate_ofMatrix _ _ fun _ _ => rfl


private def side (d : ℕ) (R s : ℚ) (i : ℕ) : Data :=
  (scalar R,(List.range d).map fun j => scalar (if j = i then s else 0))

def boxed (d : ℕ) (L : List Data) (R : ℚ) : List Data :=
  L ++ (List.range d).map (side d R 1) ++ (List.range d).map (side d R (-1))

private theorem lower {d : ℕ} (R : ℚ) (i : Fin d) :
    side d R 1 i.val = block (Form.ge (Form.const R + Form.coord i)) := by
  simp [side,scalar_eq,block,pack,Form.ge,Form.block,Form.const,Form.coord,
    List.map_range_eq_ofFn,Pi.single_apply,Fin.val_inj]

private theorem upper {d : ℕ} (R : ℚ) (i : Fin d) :
    side d R (-1) i.val = block (Form.ge (Form.const R - Form.coord i)) := by
  simp [side,scalar_eq,block,pack,Form.ge,Form.block,Form.const,Form.coord,
    List.map_range_eq_ofFn,Pi.single_apply,Fin.val_inj]
  funext j
  by_cases h : j = i <;> simp [h]

theorem boxed_eq {d : ℕ} (L : System d) (R : ℚ) :
    boxed d (blocks L) R = blocks (Equations.boxed L R) := by
  simp [boxed,blocks,Equations.boxed,List.map_range_eq_ofFn,List.map_ofFn,Function.comp_def,
    lower,upper]

section Complexity
attribute [local irreducible] RatTable.enc encRat
variable {α : Type} {e : α ↪ List Bool} {d : α → ℕ} {R : α → ℚ}

@[fun_prop] theorem boxed_comp {L : α → List Data} (hd : ComputableInPolyTime d e encUnary)
    (hL : ComputableInPolyTime L e (encList encData)) (hR : ComputableInPolyTime R e encRat) :
    ComputableInPolyTime (fun a => boxed (d a) (L a) (R a)) e (encList encData) := by
  unfold encData at *
  polytime [boxed,side,scalar]

theorem boxed_polyTime {L : ∀ a, System (d a)} (hd : ComputableInPolyTime d e encUnary)
    (hL : ComputableInPolyTime (fun a => blocks (L a)) e (encList encData))
    (hR : ComputableInPolyTime R e encRat) :
    ComputableInPolyTime (fun a => blocks (Equations.boxed (L a) (R a))) e
      (encList encData) :=
  (boxed_comp hd hL hR).of_enc_eq fun a => congrArg _ (boxed_eq (L a) (R a)).symm

end Complexity

end MatrixAlgorithms.SDP.Equations.Binary

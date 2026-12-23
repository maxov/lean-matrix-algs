import Algorithms.Solvers.SDP.Theory.Pencil
import Algorithms.Matrix.Separation.Theory.Correct

/-!
# Exact separation for a finite family of affine matrix inequalities

The first violated block supplies the cut. Families can be empty and
different blocks can have different orders. Acceptance is exact over ℝ.
-/
namespace MatrixAlgorithms.SDP
open Ellipsoid Matrix

variable {d n : ℕ}

namespace Pencil

def oracle (P : Pencil d n) : Oracle d :=
  fun c => (PSD.separate (P.eval c)).map P.cut

theorem accepted (P : Pencil d n) (c : Fin d → ℚ) :
    P.oracle c = none ↔ P.Feasible (embed c) := by
  rw [oracle,Option.map_eq_none_iff,PSD.separate_eq_none (P.eval_symm c),Feasible,value_embed]
  rfl

theorem separates (P : Pencil d n) : Separates P.oracle P.Feasible := by
  intro c a eq x hx
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp eq
  exact P.cut_valid c v (PSD.separate_negative (P.eval_symm c) hv) hx

end Pencil

structure Constraint (d : ℕ) where
  order : ℕ
  pencil : Pencil d order

abbrev System (d : ℕ) := List (Constraint d)

namespace System

def oracle (L : System d) : Oracle d := fun c => L.findSome? (fun B => B.pencil.oracle c)

def Feasible (L : System d) (x : Fin d → ℝ) := ∀ B ∈ L, B.pencil.Feasible x

theorem accepted (L : System d) (c : Fin d → ℚ) :
    oracle L c = none ↔ Feasible L (embed c) := by
  simp [oracle,List.findSome?_eq_none_iff,Pencil.accepted,Feasible]

theorem separates (L : System d) : Separates (oracle L) (Feasible L) := by
  intro c a eq x hx
  obtain ⟨B,hB,bad⟩ := List.exists_of_findSome?_eq_some eq
  exact B.pencil.separates c a bad x (hx B hB)

end System
end MatrixAlgorithms.SDP

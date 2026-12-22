import Algorithms.Matrix.Operator.Algebra

/-! Reuse the forward representation for a second, reverse-shaped view.
A typical application is a matrix and its transpose. The middle map can
itself be an arbitrary plan. -/
namespace MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

structure Sandwich (F H : Shape) (m n : ℕ) where
  square : m = n
  k : ℕ
  a : F k n
  d : H k k

namespace Plan
variable {F H : Shape} (A : Plan F) (D : Plan H) (B : Plan (fun m n => F n m))

def sandwich (same : ∀ {m n} (a : F m n), B.cells a = A.cells a) : Plan (Sandwich F H) where
  cells z := .inl z.k :: .inl 2 :: link z.k (A.cells z.a) (D.cells z.d)
  inj := by
    rintro m n ⟨rfl,k,a,d⟩ ⟨_,j,b,e⟩ eq
    simp only [List.cons.injEq,Sum.inl.injEq] at eq
    obtain ⟨rfl,_,eq⟩ := eq
    obtain ⟨_,ha,hd⟩ := link_inj eq
    rw [A.inj ha,D.inj hd]
  action z := z.square.symm ▸ (B.action z.a).comp ((D.action z.d).comp (A.action z.a))
  cost {m _} z x :=
    (D.comp A).cost ⟨z.k,z.a,z.d⟩ x +
    B.cost z.a (D.action z.d (A.action z.a x)) + 7*m + 60
  temp {m _} z := z.k + max ((D.comp A).temp ⟨z.k,z.a,z.d⟩) (m+B.temp z.a)
  depth := 5 + max (D.comp A).depth B.depth
  code := .seq (paired true (D.comp A).code B.code) copyResult
  correct := by
    rintro m n ⟨rfl,k,a,d⟩
    have rev : Certified B.code (B.cells a ++ D.cells d) (B.temp a) B.depth (B.action a) (B.cost a) :=
      Certified.append (B.correct a) (D.cells d)
    rw [same] at rev
    intro w p q u v r b s x args ptr room data vec
    exact compose_spec (a := [.inl k,.inl (A.cells a).length])
      (c := A.cells a ++ D.cells d) ((D.comp A).correct ⟨k,a,d⟩) rev args ptr room data vec

end Plan
end
end MatrixAlgorithms.Operator

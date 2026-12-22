import Algorithms.Matrix.Rational.Kernel

/-! Multiply two rational matrices already in memory. The input arrays
may overlap. All temporaries are registers or output cells. -/
namespace MatrixAlgorithms.Rational
open MatrixAlgorithms.Dense MatrixAlgorithms.Elimination Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open RAMLib.Algebraic.Rational
open scoped Matrix
noncomputable section

variable {m n k w p q u : ℕ} {s t : Data (ordered ℚ) 24}

def product : Code (ordered ℚ) 24 :=
  .seq (.op (.copy 13 4)) <| .seq (.op (.alu .wordMul 14 ![14,17])) <|
  .seq (.op (.alu .wordMul 2 ![14,12])) (block (zeroScatter term))

def productTime (m n k : ℕ) := 4*(m*k)+20*(m*k*n)+10

theorem product_call {A : Matrix (Fin m) (Fin n) ℚ} {B : Matrix (Fin n) (Fin k) ℚ}
    (one : s.regs 1 = .inl 1) (rows : s.regs 14 = .inl m) (mid : s.regs 12 = .inl n)
    (cols : s.regs 17 = .inl k) (src : s.regs 5 = .inl p) (rhs : s.regs 6 = .inl q)
    (dst : s.regs 4 = .inl u) (left : ArrayAt s w p (flat A)) (right : ArrayAt s w q (flat B))
    (hm : m < 2^w) (hn : n < 2^w) (hk : k < 2^w) (hp : p+m*n ≤ u) (hq : q+n*k ≤ u)
    (room : u+m*k < 2^w) (fit : m*k*n < 2^w) :
    ∃ t, Exec w product s t (productTime m n k) ∧
      ArrayAt t w u (flat (A*B)) ∧ UnchangedOutside s t u (m*k) := by
  let d := ((s.set 13 (.inl u)).set 14 (.inl (m*k))).set 2 (.inl (m*k*n))
  have ptr : Pointers (data d) p q u m n k :=
    ⟨⟨cast_word one,rfl⟩,cast_word dst,cast_word src,cast_word rhs,cast_word mid,cast_word cols⟩
  obtain ⟨v,run,_,out,_,rest⟩ := product_spec ptr rfl rfl
    (holds (left.keep rfl)) (holds (right.keep rfl)) hm hp hq hn hk room fit
  obtain ⟨t,call,rfl⟩ := reflectExec run
  have eq : ((A*B).map (Rat.castHom ℝ)) =
      A.map (Rat.castHom ℝ) * B.map (Rat.castHom ℝ) := Matrix.map_mul
  rw [← eq] at out
  rw [show productTime m n k = 1+(1+(1+(4*(m*k)+m*k*n*20+7))) by unfold productTime; ring]
  refine ⟨_,(exec_copy dst (by omega)).seq <|
    (exec_wordMul (i := m) (j := k) (by exact rows) (by exact cols) hm hk (by omega)).seq <|
    (exec_wordMul (i := m*k) (j := n) rfl (by exact mid) (by omega) hn fit).seq call,
    cells room out,?_⟩
  exact fun j hj => injective (rest.mem j (by simp; omega))

end
end MatrixAlgorithms.Rational

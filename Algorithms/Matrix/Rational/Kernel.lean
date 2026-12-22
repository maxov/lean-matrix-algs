import Algorithms.Matrix.Rational.Matrix
import Algorithms.Machine.Algebraic.Region
import Algorithms.Machine.Rational.Block

/-! Rational dense kernels for calls within larger programs. The
workspace, scalar registers and instruction counts follow from the
real kernels, including the singular branch. -/
namespace MatrixAlgorithms.Rational
open MatrixAlgorithms.Dense MatrixAlgorithms.Elimination Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open RAMLib.Algebraic.Rational
open scoped Matrix
noncomputable section

variable {m n k w p q u : ℕ} {s t : Data (ordered ℚ) 24}

theorem cast_word {i : Reg} (h : s.regs i = .inl p) : (data s).regs i = .inl p :=
  congrArg value h

theorem holds {A : Matrix (Fin m) (Fin n) ℚ} (h : ArrayAt s w p (flat A)) :
    Holds (data s) p (flat (A.map (Rat.castHom ℝ))) :=
  fun i => congrArg value (h.cell i)

theorem cells {A : Matrix (Fin m) (Fin n) ℚ} (fit : p+m*n < 2^w)
    (h : Holds (data s) p (flat (A.map (Rat.castHom ℝ)))) : ArrayAt s w p (flat A) :=
  ⟨fit,fun i => injective (h i)⟩

theorem outside (h : Outside (data s) (data t) p n) : UnchangedOutside s t p n :=
  fun i hi => injective (h i hi)

theorem rank_call {A : Matrix (Fin m) (Fin n) ℚ}
    (sp : GramLayout w m n p q) (one : s.regs 1 = .inl 1)
    (len : s.regs 2 = .inl (n*m)) (src : s.regs 5 = .inl p)
    (dst : s.regs 4 = .inl q) (rows : s.regs 14 = .inl m) (cols : s.regs 13 = .inl n)
    (a : ArrayAt s w p (flat A)) :
    ∃ t, Exec w (block rankTest) s t (rankTime m n) ∧
      t.regs 7 = .inr (independent ⟨m,n,A⟩) ∧ UnchangedOutside s t q (gramSpace m n) := by
  obtain ⟨d,run,flag,_,rest⟩ := rank_spec sp
    ⟨⟨cast_word one,cast_word len⟩,cast_word src,cast_word dst,cast_word rows,cast_word cols⟩
    (holds a)
  obtain ⟨t,call,rfl⟩ := reflectExec run
  refine ⟨t,call,injective (flag.trans ?_),outside rest⟩
  exact (List.cons.inj (gram_cast ⟨m,n,A⟩)).1

theorem inverse_call {A : Matrix (Fin n) (Fin n) ℚ}
    (sp : Space w n q p) (one : s.regs 1 = .inl 1) (len : s.regs 2 = .inl (n*n))
    (src : s.regs 5 = .inl q) (dst : s.regs 6 = .inl p) (dim : s.regs 14 = .inl n)
    (a : ArrayAt s w q (flat A)) :
    ∃ t, Exec w (block inverse) s t (invTime n) ∧
      ArrayAt t w p (flat A⁻¹) ∧ UnchangedOutside s t p (scratch n) := by
  obtain ⟨d,run,out,rest⟩ := inverse_spec sp
    ⟨⟨cast_word one,cast_word len⟩,cast_word src,cast_word dst,cast_word dim⟩ (holds a)
  obtain ⟨t,call,rfl⟩ := reflectExec run
  have mat := out.data
  rw [map_inverse] at mat
  have room := sp.room
  unfold scratch at room
  exact ⟨_,call,cells (by omega) mat,outside rest⟩

end
end MatrixAlgorithms.Rational

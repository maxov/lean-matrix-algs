import NonuniformCut.ScoreWork
import NonuniformCut.Tape

/-! The distribution statement concerns selection given the actual scores.
The trial generation itself is a separate computation. -/
namespace SC.Scores
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic MatrixAlgorithms.Dense

variable {n m w : ℕ} {C D G : Fin n → Fin n → ℚ}

def Runs (C D : Fin n → Fin n → ℚ) (F : Matrix (Fin m) (Fin n) ℚ)
    (w : ℕ) (S : Finset (Fin n)) : Prop :=
  ∃ k, ExecutesSlice w (program.program 26) (.initList (.inl 0) (input.encode ⟨m,n,C,D,F⟩))
    (Rational.vector.encode (List.ofFn (indicator S))) k ∧ k ≤ budget n m+1

theorem repeat_run {I : Type} [Fintype I] (v : Fin n → I → ℚ) (a : Fin m → Seed v)
    (F : Matrix (Fin m) (Fin n) ℚ) (hf : ∀ i, F i = fastSampler v (a i))
    (hw : Cslib.WordRAM.logWidth 8 (size n m) ≤ w) :
    Runs C D F w (repeatCut v C D a) := by
  have eq : result C D F 0 = repeatCut v C D a := by
    simp only [result,List.drop_zero,repeatCut,roundCut,hf]
  rw [← eq]
  exact execute ⟨m,n,C,D,F⟩ hw

theorem trial_success (hc : ∀ x y, 0 ≤ C x y) (hd : ∀ x y, 0 ≤ D x y)
    (hn : 2 ≤ n) (h : Ready D G) {B : ℝ} (hb : (gramCost C G : ℝ) ≤ B)
    (F : (Fin m → Fin (tapeLength G) → Bool) → Matrix (Fin m) (Fin n) ℚ)
    (hf : ∀ a i, F a i = fastSampler (factor G).2 (unpack G (a i)))
    (hw : Cslib.WordRAM.logWidth 8 (size n m) ≤ w) :
    1 - (1 - 1/67108864)^m ≤ prob (fun a =>
      Runs C D (F a) w (fromBits G C D a) ∧ achieves C D B (fromBits G C D a)) := by
  apply (tape_success C D G hc hd (by simpa using hn) h hb m).trans
  exact prob_mono fun a ha =>
    ⟨repeat_run (factor G).2 (fun i => unpack G (a i)) (F a) (hf a) hw,ha⟩

end SC.Scores

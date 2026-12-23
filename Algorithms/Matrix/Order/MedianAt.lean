import Algorithms.Machine.Algebraic.Spill.Slice
import Algorithms.Matrix.Order.RowMedian
import Algorithms.Machine.Algebraic.Literal

/-! Take upper medians of a resident row-major matrix. The output and
tournament scratch follow the table, so lower addresses remain live. -/
noncomputable section
namespace MatrixAlgorithms.Tournament
open Kernel RAMLib RAMLib.Algebraic Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {m n w p r : ℕ} {s : D} {A : Dense.Mat m n}

def startRows (p r m n : ℕ) : Block :=
  .seq (.op (.const 0 (.word 0))) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.const 2 (.word n))) <| .seq (.op (.const 4 (.word (r+m)))) <|
  .seq (.op (.const 7 (.word p))) <| .seq (.op (.const 17 (.word r))) <|
  .seq (.op (.const 18 (.word 0))) (.op (.const 19 (.word m)))

def rowsAt (p r m n : ℕ) : Block := .seq (startRows p r m n) loop

theorem rowsAt_spec (data : Holds s p (Dense.flat A)) (sep : p+m*n ≤ r)
    (fit : r+m+4*n+1 < 2^w) (wide : 2 < 2^w) :
    ∃ t, ExecWithin w (rowsAt p r m n) s t (m*(sortTime n+12)+10) ∧
      Holds t r (medians A) ∧ ∀ j, j < r → t.mem j = s.mem j := by
  have init : ∃ d, Exec w (startRows p r m n) s d 8 ∧ Cursor p r m n 0 d ∧ d.mem = s.mem := by
    refine ⟨_,thenDo 7 (exec_word (Nat.two_pow_pos w)) <|
      thenDo 6 (exec_word (by omega : 1 < 2^w)) <| thenDo 5 (exec_word (by omega : n < 2^w)) <|
      thenDo 4 (exec_word (by omega : r+m < 2^w)) <| thenDo 3 (exec_word (by omega : p < 2^w)) <|
      thenDo 2 (exec_word (by omega : r < 2^w)) <| thenDo 1 (exec_word (Nat.two_pow_pos w))
        (exec_word (by omega : m < 2^w)),⟨⟨rfl,rfl⟩,rfl,rfl,?_,rfl,rfl,rfl⟩,rfl⟩
    rw [Nat.mul_zero,Nat.add_zero]
    rfl
  obtain ⟨d,start,args,mem⟩ := init
  obtain ⟨t,go,out,_,fr⟩ := loop_spec (A := A) args (fun i => (congrFun mem _).trans (data i)) sep fit wide
  exact ⟨_,(start.within.seq go).mono (by omega),out,fun j hj => (fr j hj).trans (congrFun mem j)⟩

end MatrixAlgorithms.Tournament

namespace MatrixAlgorithms.Tournament
open Kernel RAMLib RAMLib.Algebraic RAMLib.Registers Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {m n w v p : ℕ} {s : Data real 6} {A : Dense.Mat m n}

def privateRows (p m n : ℕ) := Spill.runAt p (rowsAt 0 (m*n) m n)

theorem privateRows_spec (data : ∀ i, s.mem (p+24+i.val) = .inr (Dense.flat A i))
    (fit : m*n+m+4*n+1 < 2^w) (wide : 2 < 2^w) (room : p+24+2^w ≤ 2^v) :
    ∃ t, ExecWithin v (privateRows p m n) s t (10*(m*(sortTime n+12)+10)+2) ∧
      (∀ i, t.mem (p+24+m*n+i.val) = .inr (medians A i)) ∧
      ∀ j, j < p ∨ p+24+2^w ≤ j → t.mem j = s.mem j := by
  let d : D := Spill.state 24 p s.mem
  have mat : Holds d 0 (Dense.flat A) := by
    intro i
    simp only [d,Spill.state,zero_add]
    exact data i
  obtain ⟨b,go,out,_⟩ := rowsAt_spec mat (by simp) fit wide
  obtain ⟨t,run,post⟩ := Spill.runAt_spec (s := s) room go
  refine ⟨t,run,?_,post.keep⟩
  intro i
  rw [Nat.add_assoc (p+24)]
  have hi : i.val < m := i.isLt
  have bound : m*n+i.val < 2^w := (Nat.add_lt_add_left hi _).trans_le (by omega)
  exact (post.data (m*n+i.val) bound).trans (out i)

end MatrixAlgorithms.Tournament

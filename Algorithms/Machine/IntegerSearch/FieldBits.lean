module

public import Algorithms.Foundations.Arithmetic.BitWidth
public import Algorithms.Machine.IntegerSearch.FieldLog

/-! Return the bit width of the ceiling of a nonnegative field element.
The minimum width is one, including when the input is zero. -/
@[expose] public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorSemiring K]
    {r w : ℕ} {s : Data (ordered K) r} {u : Fin 4 ↪ Fin r} {x : K}

def fieldBits (u : Fin 4 ↪ Fin r) : Code (ordered K) r :=
  .seq (.op (.const (u 2) (.rational 1))) <|
  .seq (.op (.alu .add (u 0) ![u 0,u 2])) <|
  .seq (.op (.alu .add (u 2) ![u 2,u 2])) <|
  .seq (takeMax (u 0) (u 2)) (fieldClog (u 0) (u 1) (u 2) (u 3))

theorem fieldBits_spec (input : s.regs (u 0) = .inr x) (unit : s.regs (u 1) = .inl 1)
    (nn : 0 ≤ x) (fit : ⌈x⌉₊.log2+1 < 2^w) :
    let n := ⌈x⌉₊.log2+1
    ∃ t, Exec w (fieldBits u) s t (4*n+9) ∧
      t.regs (u 3) = .inl n ∧ t.regs (u 2) = .inr (2^n) ∧ Frame {u 0,u 2,u 3} ∅ s t := by
  rw [bitWidth_eq_clog nn] at fit ⊢
  intro n
  let d := s.set (u 2) (.inr 1)
  have add := exec_add (s := d) (w := w) (a := u 0) (b := u 2) (dst := u 0)
    (x := x) (y := 1) (by simp [d,Data.set,input]) (by simp [d,Data.set])
  let e := d.set (u 0) (.inr (x+1))
  have one : e.regs (u 2) = .inr 1 := by simp [e,d,Data.set]
  have twice := exec_add (dst := u 2) (w := w) one one
  rw [one_add_one_eq_two] at twice
  let f := e.set (u 2) (.inr 2)
  obtain ⟨g,pick,high,fr⟩ := takeMax_spec (s := f) (a := u 0) (b := u 2)
    (x := x+1) (y := 2) w (by simp [f,e,Data.set]) (by simp [f,Data.set])
  have inc : g.regs (u 1) = .inl 1 :=
    (fr.reg _ (by simp)).trans (by simp [f,e,d,Data.set,unit])
  obtain ⟨t,loop,ct,pow,rest⟩ := fieldClog_spec (count := u 3) (value := u 2)
    high inc fit (by simp) (by simp) (by simp)
  rw [show 4*n+9 = 1+(1+(1+(2+(4*n+4)))) by omega]
  refine ⟨_,exec_one.seq (add.seq (twice.seq (pick.seq loop))),ct,pow,?_,?_⟩
  · intro j hj
    simp at hj
    rw [rest.reg j (by simp [hj]),fr.reg j (by simp [hj])]
    simp [f,e,d,Data.set,hj]
  intro j _
  exact congrFun (rest.mem_eq.trans fr.mem_eq) j

end RAMLib.Algebraic

module
public import Algorithms.Machine.Algebraic.WordIndex
public import Algorithms.Machine.Algebraic.Array
public import Algorithms.Machine.RAM.Realization

/-! Read two leading word fields from an indexed fixed-width record.
The second field may overwrite the address register. -/
@[expose] public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w i p d x y : ℕ} {s : Data (model K less) r} {a b base stride idx one : Fin r}

def addressPair (a b base stride idx one : Fin r) : Code (model K less) r :=
  .seq (wordAddress b base stride idx) <| .seq (.op (.load a b)) <|
    .seq (.op (.alu .wordAdd b ![b,one])) (.op (.load b b))

theorem exec_addressPair (first : s.regs base = .inl p)
    (step : s.regs stride = .inl d) (index : s.regs idx = .inl i) (inc : s.regs one = .inl 1)
    (sep : base ≠ b) (ne : a ≠ b) (left : one ≠ a) (right : one ≠ b)
    (size : d < 2^w) (small : i < 2^w) (fit : p+d*i+1 < 2^w)
    (sx : x < 2^w) (sy : y < 2^w)
    (mx : s.mem (p+d*i) = .inl x) (my : s.mem (p+d*i+1) = .inl y) :
    Exec w (addressPair a b base stride idx one) s ((s.set a (.inl x)).set b (.inl y)) 5 := by
  let q := p+d*i
  let t := ((s.set b (.inl q)).set a (.inl x)).set b (.inl (q+1))
  have run : Exec w (addressPair a b base stride idx one) s (t.set b (.inl y)) 5 := by
    unfold addressPair
    exact thenDo 3 (exec_wordAddress first step index sep size small (by omega)) <|
      thenDo 2 (exec_read (a := q) (v := .inl x) (by simp [Data.set,q]) mx
        (by unfold q; omega) (decide_eq_true sx)) <|
      thenDo 1 (exec_wordAdd (u := q) (v := 1) (by simp [Data.set,ne.symm,q])
        (by simp [Data.set,left,right,inc]) fit)
      (exec_read (a := q+1) (v := .inl y) (by simp [Data.set]) my fit (decide_eq_true sy))
  convert run using 1
  simp [t,Data.set,Function.update_comm ne,Function.update_idem]

end RAMLib.Algebraic

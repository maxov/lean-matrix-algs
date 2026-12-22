module
public import Algorithms.Machine.Algebraic.Arithmetic

/-! Translate between array indices and aligned addresses. Both
directions overwrite only the designated destination register. -/
@[expose] public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w i p d : ℕ} {s : Data (model K less) r} {a base stride : Fin r}

def wordAddress (dst base stride idx : Fin r) : Code (model K less) r :=
  .seq (.op (.alu .wordMul dst ![stride,idx])) (.op (.alu .wordAdd dst ![base,dst]))

theorem exec_wordAddress {idx : Fin r} (first : s.regs base = .inl p)
    (step : s.regs stride = .inl d) (index : s.regs idx = .inl i) (ne : base ≠ a)
    (size : d < 2^w) (small : i < 2^w) (fit : p+d*i < 2^w) :
    Exec w (wordAddress a base stride idx) s (s.set a (.inl (p+d*i))) 2 := by
  have mul := exec_wordMul (dst := a) step index size small (by omega)
  have add := exec_wordAdd (x := s.set a (.inl (d*i))) (dst := a) (a := base) (b := a)
    (u := p) (v := d*i) (by simp [Data.set,ne,first]) (by simp [Data.set]) fit
  have go := mul.seq add
  simp only [Data.set,Function.update_idem] at go
  exact go

def wordIndex (a base stride : Fin r) : Code (model K less) r :=
  .seq (.op (.alu .wordSub a ![a,base])) (.op (.alu .wordDiv a ![a,stride]))

theorem exec_wordIndex (addr : s.regs a = .inl (p+d*i)) (first : s.regs base = .inl p)
    (step : s.regs stride = .inl d) (ne : stride ≠ a)
    (fit : p+d*i < 2^w) (size : d < 2^w) (pos : 0 < d) :
    Exec w (wordIndex a base stride) s (s.set a (.inl i)) 2 := by
  have sub := exec_wordSub (dst := a) addr first fit (by omega)
  rw [Nat.add_sub_cancel_left] at sub
  have div := exec_wordDiv (s := s.set a (.inl (d*i))) (dst := a) (a := a) (b := stride)
    (i := d*i) (j := d) (by simp [Data.set]) (by simp [Data.set,ne,step])
    (by omega : d*i < 2^w) size pos
  rw [Nat.mul_div_cancel_left _ pos] at div
  have go := sub.seq div
  simp only [Data.set,Function.update_idem] at go
  exact go

end RAMLib.Algebraic

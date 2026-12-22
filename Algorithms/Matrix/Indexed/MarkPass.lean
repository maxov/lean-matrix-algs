import Algorithms.Matrix.Indexed.Mark

/-! Accumulate source weights by key and update an existing flag array.
The caller supplies the address immediately before the first flag in
register 18. The weights need not follow the flags. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Mark
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {m n p q r w h z : ℕ} {s : D} {index : Fin m → Fin n} {cap : Vec n}
    {flags weights : Vec m} {K : ℝ}

def accumulate : Block :=
  .seq scatterFresh <| .seq (.op (.alu .wordAdd 4 ![18,1])) (update checkKey)

theorem accumulate_spec (head : Bounds s m) (ret : s.regs 18 = .inl p)
    (wt : s.regs 6 = .inl z) (key : s.regs 7 = .inl q) (capacity : s.regs 15 = .inl h)
    (totals : s.regs 12 = .inl r) (dst : s.regs 4 = .inl r) (cur : s.regs 13 = .inl r)
    (rows : s.regs 14 = .inl n) (scale : s.regs 16 = .inr K) (unit : s.regs 17 = .inr 1)
    (sep : p+1+m ≤ q) (lt : q+m ≤ h) (le : h+n ≤ r) (low : z+m ≤ r) (fit : r+n < 2^w)
    (prev : Holds s (p+1) flags) (ids : Indices s q index)
    (vals : Holds s z weights) (caps : Holds s h cap) :
    ∃ t, Exec w accumulate s t (4*n+27*m+11) ∧
      Holds t (p+1) (mark index (scattered index weights 0) cap K flags) ∧
      (∀ j, j < p+1 ∨ p+1+m ≤ j → j < r ∨ r+n ≤ j → t.mem j = s.mem j) := by
  obtain ⟨e,scatter,sums,f⟩ := scatterFresh_spec head dst cur rows wt key fit
    (by omega) (by omega) (.inl low) (.inl (by omega)) vals ids
  have mem (j) (lt : j < r ∨ r+n ≤ j) := f.mem j (by simp; omega)
  have one := (f.reg 1 (by decide)).trans head.one
  have dest := exec_wordAdd (dst := 4) ((f.reg 18 (by decide)).trans ret) one
    (by omega : p+1 < 2^w)
  let x := e.set 4 (.inl (p+1))
  obtain ⟨y,pass,out,_,rest⟩ := mark_spec (s := x) (p := p+1)
    (flags := flags) (cap := cap) (total := scattered index weights 0) (index := index)
    (r := r) (h := h) (K := K) ⟨one,(f.reg 2 (by decide)).trans head.len⟩
    ((f.reg 7 (by decide)).trans key) rfl ((f.reg 12 (by decide)).trans totals)
    ((f.reg 15 (by decide)).trans capacity) ((f.reg 16 (by decide)).trans scale)
    ((f.reg 17 (by decide)).trans unit) sep lt le fit
    (fun i => (mem _ (by omega)).trans (prev i))
    (fun i => (mem _ (by omega)).trans (ids i)) sums
    (fun i => (mem _ (by omega)).trans (caps i))
  refine ⟨y,?_,out,fun j hj hi => (rest j hj).trans (mem j hi)⟩
  · rw [show 4*n+27*m+11 = 4*n+m*11+7+(1+(1+(m*16+2))) by omega]
    exact scatter.seq (dest.seq pass)

end MatrixAlgorithms.Indexed.Mark

import Applications.Discrepancy.Gaussian.Theory.Taylor.Shift

import Applications.Discrepancy.Gaussian.Interpolation.Work

/-! Accumulate a binomially weighted complex coefficient. A single
rational multiplier serves both component arrays. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Translate
open MatrixDiscrepancy.Gaussian.Exact.Translation
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q i j k : ℕ} {s a t : X} {A : Table n}
    {x : ℚ} {v : Vector G m} {c : Fin m}

structure Vectors (s : X) (w p q : ℕ) (v : Vector G m) : Prop where
  len : s.regs 33 = .inl m
  one : s.regs 35 = .inl 1
  re : s.regs 36 = .inl p
  im : s.regs 37 = .inl q
  fit : m < 2^w
  realData : ArrayAt s w p (fun j : Fin m => v[j.val].1)
  endFit : q+m ≤ 2^w
  imagData : ∀ j : Fin m, s.mem (q+j.val) = .inr v[j.val].2

theorem Vectors.keep {R : Set (Fin 48)} (h : Vectors s w p q v) (f : Frame R ∅ s t)
    (ok : 33 ∉ R ∧ 35 ∉ R ∧ 36 ∉ R ∧ 37 ∉ R) : Vectors t w p q v :=
  ⟨(f.reg _ ok.1).trans h.len,(f.reg _ ok.2.1).trans h.one,
   (f.reg _ ok.2.2.1).trans h.re,(f.reg _ ok.2.2.2).trans h.im,h.fit,
   h.realData.keep f.mem_eq,h.endFit,fun j => (congrFun f.mem_eq _).trans (h.imagData j)⟩

structure Input (s : X) (w p q : ℕ) (v : Vector G m) (x : ℚ) : Prop extends Vectors s w p q v where
  arg : s.regs 38 = .inr x

def add : Prog :=
  .seq (loadAt 12 14 36 3) <| .seq (loadAt 13 14 37 3) <|
  .seq (.op (.alu .mul 12 ![8,12])) <| .seq (.op (.alu .mul 13 ![8,13])) <|
  .seq (.op (.alu .add 10 ![10,12])) (.op (.alu .add 11 ![11,13]))

theorem add_spec (g : Input s w p q v x) (idx : s.regs 3 = .inl c.val)
    (wt : s.regs 8 = .inr (weight x j c.val)) (acc : Pair s 10 11 (accum v x j c.val)) :
    ∃ t, Exec w add s t 8 ∧ Pair t 10 11 (accum v x j (c.val+1)) ∧
      Frame {10,11,12,13,14} ∅ s t := by
  let z := weight x j c.val
  have left := g.realData.fit
  have right := g.endFit
  have aux : ∃ t, Exec w add s t 8 ∧ Pair t 10 11 (accum v x j (c.val+1)) := by
    rw [Translation.step v x j c]
    exact ⟨_,thenDo 6 (exec_loadFieldAt g.re idx (by omega) (g.realData.cell c)) <|
      thenDo 4 (exec_loadFieldAt (a := q) (i := c.val) (by exact g.im) (by exact idx)
        (by omega) (g.imagData c)) <|
      thenDo 3 (exec_mul (x := z) (y := v[c.val].1) (by exact wt) rfl) <|
      thenDo 2 (exec_mul (x := z) (y := v[c.val].2) (by exact wt) rfl) <|
      thenDo 1 (exec_add (x := (accum v x j c.val).1) (y := z*v[c.val].1)
        (by exact acc.1) rfl)
        (exec_add (x := (accum v x j c.val).2) (y := z*v[c.val].2)
          (by exact acc.2) rfl),rfl,rfl⟩
  obtain ⟨_,run,out⟩ := aux
  exact ⟨_,run,out,Frame.scratch run.within _ (by decide)⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Translate

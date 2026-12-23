import Applications.Discrepancy.Gaussian.Inverse.Load

/-! Select a signed component using three constant-cost branches.
Each branch charges for both possible paths. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Double
open Matrix MatrixAlgorithms.Dense
open MatrixDiscrepancy.RationalProjector.RowSelect.RAM (High invertGram invert_spec)
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n w p q b r : ℕ} {s a t : X} {A : Table n} {x : G}

def choose : Prog :=
  .seq (.op (.alu .neg 16 ![15])) <| .seq (.op (.copy 8 14)) <|
  .seq (replaceIf (belowLength 10 24) 16 14) <|
  .seq (replaceIf (belowLength 10 24) 8 15) (replaceIf (belowLength 9 24) 8 16)

theorem choose_spec {i j : Fin (n+n)} (dim : s.regs 24 = .inl n)
    (row : s.regs 9 = .inl i.val) (col : s.regs 10 = .inl j.val)
    (pair : Pair s 14 15 x) (fit : n+n < 2^w) :
    ∃ t, Exec w choose s t 8 ∧ t.regs 8 = .inr (select i j x) := by
  let a := (s.set 16 (.inr (-x.2))).set 8 (.inr x.1)
  have h : n < 2^w := by omega
  have bound := j.isLt.trans fit
  obtain ⟨b,first,top,f⟩ := replaceIf_spec (s := a) (a := 16) (b := 14) (x := -x.2)
    (y := x.1) rfl pair.1 (wordLt_eval (idx := 10) (len := 24) bound h col dim)
  obtain ⟨c,second,bot,g⟩ := replaceIf_spec (a := 8) (b := 15) (x := x.1) (y := x.2)
    (f.reg _ (by decide)) ((f.reg _ (by decide)).trans pair.2)
    (wordLt_eval (idx := 10) (len := 24) bound h ((f.reg _ (by decide)).trans col)
      ((f.reg _ (by decide)).trans dim))
  obtain ⟨t,third,out,_⟩ := replaceIf_spec bot ((g.reg 16 (by decide)).trans top)
    (wordLt_eval (idx := 9) (len := 24) (i.isLt.trans fit) h
      ((g.reg _ (by decide)).trans ((f.reg _ (by decide)).trans row))
      ((g.reg _ (by decide)).trans ((f.reg _ (by decide)).trans dim)))
  exact ⟨_,thenDo 7 (exec_neg pair.2) <| thenDo 6 (move (f := x.1) (by exact pair.1)) <|
    thenDo 4 first (second.seq third),out⟩

def entry : Prog := .seq locate (.seq get choose)

theorem entry_spec (z : Fin ((n+n)*(n+n))) (idx : s.regs 3 = .inl z.val)
    (dim : s.regs 24 = .inl n) (stride : s.regs 31 = .inl (n+n))
    (re : s.regs 26 = .inl p) (im : s.regs 27 = .inl q)
    (mat : Stored s w p q A) (fit : (n+n)*(n+n) < 2^w) :
    ∃ t, Exec w entry s t 18 ∧ t.regs 8 = .inr (flat (doubled A) z) ∧
      Frame {i : Fin 48 | 8 ≤ i ∧ i < 24} ∅ s t := by
  obtain ⟨a,go,row,col,off,f⟩ := locate_spec z idx dim stride fit
  obtain ⟨b,read,data,g⟩ := get_spec _ off ((f.reg _ (by decide)).trans re)
    ((f.reg _ (by decide)).trans im) (mat.keep f.mem_eq)
  rw [flat_apply] at data
  obtain ⟨t,pick,out⟩ := choose_spec (i := z.divNat) (j := z.modNat)
    ((g.reg _ (by decide)).trans ((f.reg _ (by decide)).trans dim))
    ((g.reg _ (by decide)).trans row) ((g.reg _ (by decide)).trans col)
    data ((Nat.le_mul_self _).trans_lt fit)
  have run : Exec w entry s t 18 := thenDo 12 go (read.seq pick)
  exact ⟨_,run,by rw [flat,doubled_entry]; exact out,Frame.scratch run.within _ (by decide)⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Double

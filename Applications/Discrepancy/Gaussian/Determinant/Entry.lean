import Applications.Discrepancy.Gaussian.Determinant.Load

/-! Form one reduced Gaussian entry. The numerator, quotient and
pivot contribution stay in registers, so no temporary cell is needed. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k lo hi : ℕ} {s a t : X}
    {x y z : G} {A : Table n} {B : Table (n+1)} {c : Fin (n+1)}

abbrev temps : Set (Fin 48) := {l | 8 ≤ l ∧ l ≤ 17}
abbrev scratch : Set (Fin 48) := {l | (8 ≤ l ∧ l ≤ 17) ∨ l = 23 ∨ l = 24}

theorem Stage.keep (h : Stage s p q r u B c) (f : Frame scratch ∅ s a) : Stage a p q r u B c :=
  ⟨h.args.keep (fun i hi => f.reg i (by simp [scratch]; omega)),h.ne,
    h.pivot.keep f (by decide) (by decide),(f.reg 20 (by decide)).trans h.idx,
    (f.reg 21 (by decide)).trans h.dim,(f.reg 22 (by decide)).trans h.count,
    (f.reg 25 (by decide)).trans h.row⟩

def correct : Prog :=
  .seq multiplier <| .seq (loadCol 25) <| .seq multiply <| .seq (loadCol 23) <|
  .seq (.op (.alu .sub 8 ![10,8])) (.op (.alu .sub 9 ![11,9]))

theorem correct_spec {i j : Fin n} (h : Stage s p q r u B c) (mat : Stored s w p q B)
    (row : s.regs 23 = .inl ((c.succAbove i).val*(n+1))) (col : s.regs 24 = .inl j.succ.val) :
    ∃ t, Exec w correct s t 34 ∧ Pair t 8 9 (next B c i j) := by
  obtain ⟨a,ratio,x,f⟩ := multiplier_spec (i := c.succAbove i) h mat row
  have ga := h.args.keep (fun i hi => f.reg i (by simp; omega))
  obtain ⟨b,left,y,g⟩ := loadCol_spec (i := c) (j := j.succ) ga (mat.keep f.mem_eq)
    ((f.reg 25 (by decide)).trans h.row) ((f.reg 24 (by decide)).trans col)
  obtain ⟨u,prod,v,_⟩ := multiply_spec w (x.keep g (by decide) (by decide)) y
  have total := ratio.seq (left.seq prod)
  have ft := Frame.scratch total.within temps rfl
  have gu := h.args.keep (fun i hi => ft.reg i (by simp [temps]; omega))
  obtain ⟨l,right,z,k⟩ := loadCol_spec (i := c.succAbove i) (j := j.succ) gu (mat.keep ft.mem_eq)
    ((ft.reg 23 (by decide)).trans row) ((ft.reg 24 (by decide)).trans col)
  have t := v.keep k (by decide) (by decide)
  let y := mul (div (B (c.succAbove i) 0) (B c 0)) (B c j.succ)
  exact ⟨_,ratio.seq <| left.seq <| prod.seq <| right.seq <|
    thenDo 1 (exec_sub z.1 t.1) (exec_sub (x := (B (c.succAbove i) j.succ).2) (y := y.2)
      (by exact z.2) (by exact t.2)),rfl,rfl⟩

def entry : Prog := .seq indices correct

theorem entry_spec (z : Fin (n*n)) (sp : Space w lo hi p q r u (n+1))
    (h : Stage s p q r u B c) (mat : Stored s w p q B) (idx : s.regs 3 = .inl z.val) :
    ∃ t, ExecWithin w entry s t 41 ∧ Pair t 8 9 (flat (next B c) z) ∧ Frame scratch ∅ s t := by
  obtain ⟨a,run,row,col,f⟩ := indices_spec z h sp.dim sp.square sp.swap.square idx
  obtain ⟨t,form,out⟩ := correct_spec (i := z.divNat) (j := z.modNat)
    (h.keep (f.mono (by intro i ht; simp [scratch] at ht ⊢; tauto) (by exact Set.Subset.rfl)))
    (mat.keep f.mem_eq) row col
  have e : ExecWithin w entry s t 41 := run.seq form.within
  exact ⟨_,e,out,Frame.scratch e _ (by decide)⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM

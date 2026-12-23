import Applications.Discrepancy.Projection.Matrix.Steps

/-! Form I minus the last product in place. Use the Kronecker delta
block from pivot elimination and read each entry before replacing it. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p b w i j k : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n}
    {S : Finset (Fin n)} {s t a : X}
    {m q r : ℕ} {M : Matrix (Fin k) (Fin d) ℚ}
    {v : Fin d → ℚ}

def difference : Prog :=
  .seq (.op (.alu .wordDiv 9 ![3,27])) <| .seq (.op (.alu .wordMod 17 ![3,27])) <|
  .seq delta <| .seq (loadAt 9 10 38 3) (.op (.alu .sub 8 ![8,9]))

theorem difference_spec {A : Matrix (Fin d) (Fin d) ℚ} (z : Fin (d*d)) (hd : d < 2^w)
    (dim : s.regs 27 = .inl d) (ptr : s.regs 38 = .inl r) (idx : s.regs 3 = .inl z.val)
    (fit : r+d*d < 2^w) (cell : s.mem (r+z.val) = .inr (flat A z)) :
    ∃ t, Exec w difference s t 8 ∧ t.regs 8 = .inr (flat (1-A) z) ∧
      Frame {8,9,10,17} ∅ s t := by
  have pos := Nat.zero_lt_of_lt z.modNat.isLt
  have here : z.val < 2^w := by omega
  let x := (s.set 9 (.inl z.divNat.val)).set 17 (.inl z.modNat.val)
  obtain ⟨a,diag,bit,fr⟩ := delta_spec (s := x) (x := z.divNat) (y := z.modNat) hd rfl rfl
  have rd := exec_loadFieldAt (w := w) (dst := 9) (tmp := 10)
    ((fr.reg 38 (by decide)).trans ptr) ((fr.reg 3 (by decide)).trans idx)
    (by omega) ((congrFun fr.mem_eq _).trans cell)
  have aux : ∃ t, Exec w difference s t 8 ∧ t.regs 8 = .inr (flat (1-A) z) :=
    ⟨_,thenDo 7 (exec_wordDiv idx dim here hd pos) <|
      thenDo 6 (exec_wordMod (i := z.val) (j := d) (by exact idx) (by exact dim) here hd pos) <|
      thenDo 3 diag <| thenDo 1 rd (exec_sub
        (x := (1 : Matrix (Fin d) (Fin d) ℚ) z.divNat z.modNat) (y := flat A z)
        (by exact bit) rfl),rfl⟩
  obtain ⟨t,run,val⟩ := aux
  exact ⟨_,run,val,Frame.scratch run.within _ (by decide)⟩

def subSlots : Tabulate 48 := ⟨3,2,25,38,8,10,by decide,by decide⟩

def subtract : Prog :=
  .seq (.op (.alu .wordMul 2 ![27,27])) (subSlots.program difference)

def subCost (d : ℕ) := 1+(1+(d*d*(8+3+2)+2))

theorem subtract_spec {A : Matrix (Fin d) (Fin d) ℚ} (hd : d < 2^w)
    (one : s.regs 25 = .inl 1) (dim : s.regs 27 = .inl d) (ptr : s.regs 38 = .inl r)
    (mat : ArrayAt s w r (flat A)) :
    ∃ t, Exec w subtract s t (subCost d) ∧ High s t ∧ ArrayAt t w r (flat (1-A)) ∧
      UnchangedOutside s t r (d*d) := by
  let a := s.set 2 (.inl (d*d))
  let P (r : Fin 48) := r = 2 ∨ 24 ≤ r
  have keep : High s a := fun _ hi => Function.update_of_ne (by omega) _ _
  have room := mat.fit
  have fit : d*d < 2^w := by omega
  have init := exec_wordMul (dst := 2) dim dim hd hd fit
  obtain ⟨t,run,_,out,regs,rest⟩ := subSlots.spec P (b := 8) (element := difference)
    (s := a) (z := fun i => .inr (flat (1-A) i))
    (fun i hi => by change i ≠ 3 ∧ i ≠ 10; unfold P at hi; omega) (by decide)
    (fun _ => rfl) one rfl ptr fit room.le rfl (by
      intro u x e
      have f := keep.trans (t := x) (fun j hj => e.keep j (Or.inr hj))
      obtain ⟨y,step,val,fr⟩ := difference_spec (A := A) u hd
        ((f 27 (by decide)).trans dim) ((f 38 (by decide)).trans ptr) e.idx room
        ((e.rest _ (Or.inr le_rfl)).trans (mat.cell u))
      exact ⟨_,step,val,(fr.reg 3 (by decide)).trans e.idx,
        fun i hi => fr.reg i (by unfold P at hi; simp; omega),fr.mem_eq⟩)
  exact ⟨_,init.seq run,keep.trans (fun i hi => regs i (Or.inr hi)),⟨room,out⟩,rest⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM

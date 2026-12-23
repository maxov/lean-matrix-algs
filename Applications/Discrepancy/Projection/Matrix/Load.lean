import Applications.Discrepancy.Projection.Matrix.Layout

/-! Load one transposed entry and the corresponding weight. The
division follows the total field quotient, including zero weights. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p b w i j k : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n}
    {S : Finset (Fin n)} {s t a : X}
    {m q r : ℕ} {M : Matrix (Fin k) (Fin d) ℚ}
    {v : Fin d → ℚ}

def get : Prog :=
  .seq (.op (.alu .wordDiv 9 ![3,31])) <| .seq (.op (.alu .wordMod 10 ![3,31])) <|
  .seq (.op (.alu .wordMul 10 ![10,27])) <| .seq (.op (.alu .wordAdd 10 ![10,9])) <|
  .seq (loadAt 8 10 30 10) (loadAt 9 10 25 9)

theorem get_spec (z : Fin (d*k)) (h : Space w p q k d) (g : Sources s p q k d)
    (mat : ArrayAt s w q (flat M)) (weights : ArrayAt s w 1 v) (idx : s.regs 3 = .inl z.val) :
    ∃ t, Exec w get s t 8 ∧ t.regs 8 = .inr (M z.modNat z.divNat) ∧
      t.regs 9 = .inr (v z.divNat) ∧ Frame {8,9,10} ∅ s t := by
  let x := z.divNat
  let i := z.modNat
  have fit := h.leftEnd
  have hi : z.val < 2^w := by omega
  have pos : 0 < k := Nat.zero_lt_of_lt i.isLt
  have room := mat.fit
  have off : i.val*d+x.val < k*d := by
    rw [add_comm,mul_comm i.val]
    exact offset_lt i x
  have space := weights.fit
  have cell : s.mem (q+(i.val*d+x.val)) = .inr (M i x) := by
    rw [← Nat.add_assoc]; exact atCell mat i x
  have aux : ∃ t, Exec w get s t 8 ∧ t.regs 8 = .inr (M i x) ∧ t.regs 9 = .inr (v x) :=
    ⟨_,thenDo 7 (exec_wordDiv idx g.rows hi h.dim pos) <|
      thenDo 6 (exec_wordMod (i := z.val) (j := k) (by exact idx) (by exact g.rows) hi h.dim pos) <|
      thenDo 5 (exec_wordMul (i := i.val) (j := d) rfl (by exact g.cols)
        (i.isLt.trans h.dim) h.cols (by omega)) <|
      thenDo 4 (exec_wordAdd (u := i.val*d) (v := x.val) rfl rfl (by omega)) <|
      thenDo 2 (exec_loadFieldAt (a := q) (i := i.val*d+x.val) (by exact g.src)
        rfl (by omega) cell)
        (exec_loadFieldAt (a := 1) (i := x.val) (by exact g.one) rfl (by omega) (weights.cell x)),
      rfl,rfl⟩
  obtain ⟨t,run,a,b⟩ := aux
  exact ⟨t,run,a,b,Frame.scratch run.within _ (by decide)⟩

def ratio : Prog := .seq get (checkedDiv 8 9 11)

theorem ratio_spec (z : Fin (d*k)) (h : Space w p q k d) (g : Sources s p q k d)
    (mat : ArrayAt s w q (flat M)) (weights : ArrayAt s w 1 v) (idx : s.regs 3 = .inl z.val) :
    ∃ t, Exec w ratio s t 12 ∧ t.regs 8 = .inr (flat (weighted M v) z) ∧
      Frame {8,9,10,11} ∅ s t := by
  obtain ⟨a,run,num,den,_⟩ := get_spec z h g mat weights idx
  obtain ⟨t,div,out,_,_⟩ := checkedDiv_spec (flag := 11) w num den (by decide) (by decide)
  have e : Exec w ratio s t 12 := run.seq div
  exact ⟨_,e,out,Frame.scratch e.within _ (by decide)⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM

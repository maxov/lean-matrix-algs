import Applications.Cut.Nonuniform.Grid.Scan

/-! Outside the grid the contribution is zero. Inside, positivity of the
grid size and of the tie count justifies both variable divisions. -/
namespace SC.Compressed
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
variable {n m w p q : ℕ} {s d : Scores.State} {k : Fin n → ℕ} {X : Fin n → ℚ}

def contribute : Block :=
  .seq (.op (.alu .sub 11 ![11,10])) <| .seq (.op (.alu .div 11 ![11,6])) <|
  .seq (.op (.alu .add 12 ![12,13])) <| .seq (.op (.alu .div 12 ![12,8])) <|
  .seq (.op (.alu .mul 11 ![11,12])) <| .seq (.op (.alu .div 11 ![11,14]))
    (.op (.alu .add 9 ![9,11]))

def charge : Block := .branch (.test .lt ![10,6]) contribute .skip

theorem charge_spec {a : Stats} {v : ℚ} (w : ℕ) (h : Acc s a)
    (t : s.regs 10 = .inr (n : ℚ)) (mesh : s.regs 6 = .inr (m : ℚ))
    (two : s.regs 8 = .inr 2) (old : s.regs 9 = .inr v) (ok : a.ties ≠ 0) :
    ∃ d, ExecWithin w charge s d 8 ∧ d.regs 9 = .inr (v+term a m n) := by
  have test := lt_eval w t mesh
  rw [term]
  split
  · rename_i lt
    have pos : (m : ℚ) ≠ 0 := ((Nat.cast_nonneg n).trans_lt lt).ne'
    have calcRun : ∃ d, Exec w contribute s d 7 ∧ d.regs 9 =
        .inr (v+(a.stop - n) / m * ((a.high + a.low) / 2) / a.ties) := by
      refine ⟨_,thenDo 6 (exec_sub h.stop t) <|
        thenDo 5 (exec_div (x := a.stop - n) rfl (by exact mesh) pos) <|
        thenDo 4 (exec_add (x := a.high) (y := a.low) (by exact h.high) (by exact h.low)) <|
        thenDo 3 (exec_div (x := a.high+a.low) (y := 2) rfl (by exact two) (by norm_num)) <|
        thenDo 2 (exec_mul (x := (a.stop-n)/m) (y := (a.high+a.low)/2) rfl rfl) <|
        thenDo 1 (exec_div (x := (a.stop-n)/m*((a.high+a.low)/2)) rfl (by exact h.ties) ok)
          (exec_add (x := v) (by exact old) rfl),rfl⟩
    obtain ⟨d,run,hv⟩ := calcRun
    exact ⟨d,⟨8,le_rfl,.branch_pos (test.trans (by simp [lt])) run⟩,hv⟩
  · rename_i no
    rw [add_zero]
    exact ⟨s,⟨2,by decide,.branch_neg (test.trans (by simp [no])) .skip⟩,old⟩

def event : Block := .seq (loadAt 10 10 4 3) (.seq collect charge)

theorem event_spec (i : Fin n) {v : ℚ} (h : Arrays s w p q m k X)
    (idx : s.regs 3 = .inl i.val) (old : s.regs 9 = .inr v) :
    ∃ d, ExecWithin w event s d (2+((6+(n*(14+2)+2))+8)) ∧
      d.regs 9 = .inr (v+price k m X i) := by
  have room := h.keys.fit
  have load := exec_loadFieldAt (dst := 10) (tmp := 10) h.entry idx
    (show p+i.val < 2^w by omega) (h.keys.cell i)
  have pre := h.keep (Frame.scratch load.within {10} (by decide)) (by decide)
  obtain ⟨b,run,acc⟩ := collect_spec i pre idx rfl
  have fr := Frame.scratch run {11,12,13,14,15,16,17} (by decide)
  have pos : (stats k m X i (seen n n)).ties ≠ 0 := by
    rw [show seen n n = Finset.univ by simp [seen]]
    exact Nat.cast_ne_zero.mpr (count_pos k i).ne'
  obtain ⟨d,put,out⟩ := charge_spec (n := k i) (m := m) w acc
    ((fr.reg 10 (by decide)).trans rfl) ((fr.reg 6 (by decide)).trans h.mesh)
    ((fr.reg 8 (by decide)).trans h.two) ((fr.reg 9 (by decide)).trans old) pos
  rw [done] at out
  exact ⟨d,load.within.seq (run.seq put),out⟩

end SC.Compressed

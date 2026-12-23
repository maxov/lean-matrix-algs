import Applications.Cut.Nonuniform.Mesh.Layout

/-! Take the largest radius-to-distance ratio, using total division on
the diagonal and at coincident vertices. -/
namespace SC.MeshRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n w : ℕ} {s a b : Scores.State} {d : Fin n → Fin n → ℚ} {v : Fin n → ℚ}
    {r : ℚ} {x : Fin n}

def ratio : Block :=
  .seq (loadAt 17 17 9 15) <| .seq (.op (.alu .mul 16 ![12,7]))
    (checkedDiv 16 17 18)

def ratioStep : Block :=
  .seq ratio <| .seq (takeMax 20 16) (.op (.alu .wordAdd 15 ![15,1]))

def maximum : Block :=
  .seq (.seq (.op (.const 15 (.word 0))) (.op (.const 20 (.rational 0))))
    (.loop (belowLength 15 27) ratioStep)

theorem ratio_spec (h : Layout s w d v r x) (i : Fin (n*n)) (idx : s.regs 15 = .inl i.val) :
    ∃ a, Exec w ratio s a 7 ∧ a.regs 16 = .inr (r/d i.divNat i.modNat) := by
  have room := h.dist.fit
  have read := exec_loadFieldAt (dst := 17) (tmp := 17) h.mat idx
    (show table n+i.val < 2^w by omega) (h.dist.cell i)
  let a := ((s.set 17 (.inl (table n+i.val))).set 17 (.inr (d i.divNat i.modNat)))
  have move := exec_mul (w := w) (s := a) (dst := 16) (a := 12) (b := 7)
    (x := r) (y := 1) h.radius h.unit
  obtain ⟨b,div,out,_,_⟩ := checkedDiv_spec (a := 16) (b := 17) (flag := 18)
    (s := a.set 16 (.inr (r*1))) (x := r*1) (y := d i.divNat i.modNat)
    w rfl rfl (by decide) (by decide)
  rw [mul_one] at out
  exact ⟨b,read.seq (move.seq div),out⟩

theorem maximum_spec (h : Layout s w d v r x) :
    ∃ a, Exec w maximum s a (2+(n*n*(10+2)+2)) ∧ a.regs 20 = .inr (peak d r (n*n)) := by
  have room := h.dist.fit
  let I (j : ℕ) (b : Scores.State) := Layout b w d v r x ∧ b.regs 15 = .inl j ∧
    b.regs 20 = .inr (peak d r j)
  let u := (s.set 15 (.inl 0)).set 20 (.inr 0)
  have start : Exec (M := Q) w (.seq (.op (.const 15 (.word 0))) (.op (.const 20 (.rational 0))))
      s u 2 := thenDo 1 (exec_word (Nat.two_pow_pos _)) exec_zero
  have init : I 0 u :=
    ⟨h.keep (Frame.scratch start.within {15,20} (by decide)) (by decide),rfl,
      by rw [peak_zero]; rfl⟩
  have iter (j : ℕ) (b : Scores.State) (inv : I j b) (lt : j < n*n) :
      ∃ e, Exec w ratioStep b e 10 ∧ I (j+1) e := by
    obtain ⟨l,idx,old⟩ := inv
    let i : Fin (n*n) := ⟨j,lt⟩
    obtain ⟨a,calcRun,val⟩ := ratio_spec l i idx
    have fr := Frame.scratch calcRun.within {16,17,18} (by decide)
    obtain ⟨c,pick,best,f⟩ := takeMax_spec w ((fr.reg 20 (by decide)).trans old) val
    have bump := exec_wordAdd (dst := 15)
      ((f.reg 15 (by decide)).trans ((fr.reg 15 (by decide)).trans idx))
      ((f.reg 1 (by decide)).trans ((fr.reg 1 (by decide)).trans l.one))
      (show j+1 < 2^w by omega)
    have step : Exec w ratioStep b (c.set 15 (.inl (j+1))) 10 := calcRun.seq (pick.seq bump)
    refine ⟨_,step,l.keep (Frame.scratch step.within {15,16,17,18,20} (by decide)) (by decide),rfl,?_⟩
    rw [peak_next d r i]
    exact best
  obtain ⟨b,run,_,_,out⟩ := scanExact 15 27 (show n*n < 2^w by omega) I
    (fun _ _ a => ⟨a.2.1,a.1.size⟩) init iter
  exact ⟨b,start.seq run,out⟩

end SC.MeshRAM

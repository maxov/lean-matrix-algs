import Applications.Cut.Nonuniform.Score.Compare

/-! A single sweep keeps the answer in registers, so multiple rows can be
compared before allocating a cut vector. -/
namespace SC.Scores
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic MatrixAlgorithms.Dense
variable {n w p q r : ℕ} {C D : Fin n → Fin n → ℚ} {f : Fin n → ℚ} {s d : State} {t : ℚ}

private def visit : Block := .seq (loadAt 13 13 4 3) (.seq count update)

def rowStep : Block := .seq visit (.op (.alu .wordAdd 3 ![3,1]))

def sweep : Block :=
  .seq (.seq (.op (.const 3 (.word 0))) (.op (.const 16 (.rational 0))))
    (.loop (belowLength 3 2) rowStep)

def rowCost (n : ℕ) := 2+(n*(2+((3+(n*n*(16+2)+2))+(11+1))+2)+2)

theorem row_spec (h : Row s w p q r C D f) (zero : s.regs 8 = .inr 0) :
    ∃ d, ExecWithin w sweep s d (rowCost n) ∧ Saved d (least (candidates C D f n)) := by
  have room := h.data.fit
  have fit : n < 2^w := by omega
  let I (i : ℕ) (d : State) := Row d w p q r C D f ∧ d.regs 8 = .inr 0 ∧ d.regs 3 = .inl i ∧
    Saved d (least (candidates C D f i))
  let u := (s.set 3 (.inl 0)).set 16 (.inr 0)
  have start : Exec (M := Q) w (.seq (.op (.const 3 (.word 0))) (.op (.const 16 (.rational 0)))) s u 2 :=
    thenDo 1 (exec_word (by omega : 0 < 2^w)) exec_zero
  have init : I 0 u := by
    refine ⟨⟨h.toWeights.keep (Frame.scratch start.within {3,16} (by decide)) (by decide),
      h.ptr,⟨h.data.fit,h.data.cell⟩⟩,zero,rfl,?_⟩
    rw [first]
    rfl
  have iter (i : ℕ) (a : State) (inv : I i a) (hi : i < n) :
      ∃ b, ExecWithin w rowStep a b (2+((3+(n*n*(16+2)+2))+(11+1))) ∧ I (i+1) b := by
    obtain ⟨row,hz,idx,old⟩ := inv
    let j : Fin n := ⟨i,hi⟩
    have read := exec_loadFieldAt (dst := 13) (tmp := 13) row.ptr idx
      (show r+i < 2^w by omega) (row.data.cell j)
    have keep := Frame.scratch read.within {13} (by decide)
    obtain ⟨b,calcRun,c,e⟩ := count_spec (row.keep keep (by decide)) (t := f j) rfl
    have intact := Frame.scratch calcRun {10,11,12,14,15,19} (by decide)
    obtain ⟨v,chooseRun,hv⟩ := update_spec w
      ((old.keep keep (by decide)).keep intact (by decide))
      ((intact.reg 8 (by decide)).trans hz)
      ((intact.reg 13 (by decide)).trans rfl) c e
    have before : ExecWithin w visit a v (2+((3+(n*n*(16+2)+2))+11)) :=
      read.within.seq (calcRun.seq chooseRun)
    have fr := Frame.scratch before {10,11,12,13,14,15,16,17,18,19} (by decide)
    have bump := exec_wordAdd (dst := 3) ((fr.reg 3 (by decide)).trans idx)
      ((fr.reg 1 (by decide)).trans row.one) (show i+1 < 2^w by omega)
    have run := before.seq bump.within
    have pre := row.keep fr (by decide)
    refine ⟨_,run,⟨pre.toWeights.keep (Frame.set ..) (by decide),pre.ptr,
      ⟨pre.data.fit,pre.data.cell⟩⟩,(fr.reg 8 (by decide)).trans hz,rfl,?_⟩
    rw [step C D f j]
    exact hv.keep (Frame.set ..) (by decide)
  obtain ⟨v,run,_,_,_,saved⟩ := scan 3 2 fit I (fun _ _ a => ⟨a.2.2.1,a.1.size⟩) init iter
  exact ⟨v,start.within.seq run,saved⟩

end SC.Scores

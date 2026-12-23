import Applications.Cut.Nonuniform.Radius.Theory.Selection
import Applications.Cut.Nonuniform.Score.Pair

/-! A zero accumulator denotes the absence of an eligible distance.
All eligible radii are strictly positive. -/
namespace SC.Radii
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n i j p w r : ℕ} {s a b : Scores.State} {d : Fin n → Fin n → ℚ} {lo z q : ℚ}

def consider : Block :=
  .branch (.test .lt ![6,11])
    (.branch (.test .lt ![11,9]) .skip
      (.branch (.test .lt ![6,10]) (takeMin 10 11) (.op (.alu .add 10 ![11,6]))))
    .skip

theorem consider_spec (w : ℕ) (zero : s.regs 6 = .inr 0) (cut : s.regs 9 = .inr lo)
    (acc : s.regs 10 = .inr z) (arg : s.regs 11 = .inr q) :
    ∃ a, ExecWithin w consider s a 6 ∧ a.regs 10 = .inr (select lo z q) := by
  have pos := lt_eval w zero arg
  have low := lt_eval w arg cut
  have seen := lt_eval w zero acc
  unfold select
  split
  · rename_i h
    rw [decide_eq_true h] at pos
    split
    · rename_i l
      exact ⟨s,⟨2,by decide,.branch_pos pos (.branch_pos (low.trans (by simp [l])) .skip)⟩,acc⟩
    · rename_i l
      rw [decide_eq_false l] at low
      split
      · rename_i g
        obtain ⟨a,run,out,_⟩ := takeMin_spec w acc arg
        exact ⟨a,⟨6,le_rfl,.branch_pos pos (.branch_neg low
          (.branch_pos (seen.trans (by simp [g])) run))⟩,out⟩
      · rename_i g
        exact ⟨_,⟨6,le_rfl,.branch_pos pos (.branch_neg low
          (.branch_neg (seen.trans (by simp [g])) (exec_add arg zero)))⟩,by simp [Data.set]⟩
  · rename_i h
    exact ⟨s,⟨2,by decide,.branch_neg (pos.trans (by simp [h])) .skip⟩,acc⟩

structure DataAt (s : Scores.State) (w p : ℕ) (d : Fin n → Fin n → ℚ) : Prop where
  one : s.regs 1 = .inl 1
  len : s.regs 2 = .inl (n*n)
  src : s.regs 4 = .inl p
  zero : s.regs 6 = .inr 0
  divisor : s.regs 8 = .inr 4096
  mat : ArrayAt s w p (flat (Matrix.of d))

theorem DataAt.keep (h : DataAt s w p d) (f : Frame {3,10,11} ∅ s a) : DataAt a w p d :=
  ⟨(f.reg 1 (by decide)).trans h.one,(f.reg 2 (by decide)).trans h.len,
    (f.reg 4 (by decide)).trans h.src,(f.reg 6 (by decide)).trans h.zero,
    (f.reg 8 (by decide)).trans h.divisor,h.mat.keep f.mem_eq⟩

def visit : Block :=
  .seq (loadAt 11 11 4 3) <| .seq (.op (.alu .div 11 ![11,8])) <|
    .seq consider (.op (.alu .wordAdd 3 ![3,1]))

theorem visit_spec (u : Fin (n*n)) (h : DataAt s w p d) (cut : s.regs 9 = .inr lo)
    (idx : s.regs 3 = .inl u.val) (acc : s.regs 10 = .inr (best (options d lo u.val))) :
    ∃ a, ExecWithin w visit s a 10 ∧ a.regs 3 = .inl (u.val+1) ∧
      a.regs 10 = .inr (best (options d lo (u.val+1))) := by
  have fit := h.mat.fit
  have read := exec_loadFieldAt (w := w) (dst := 11) (tmp := 11) h.src idx (by omega) (h.mat.cell u)
  let b := (s.set 11 (.inl (p+u.val))).set 11 (.inr (d u.divNat u.modNat))
  have div := exec_div (s := b) (w := w) (dst := 11) (a := 11) (x := d u.divNat u.modNat)
    rfl (show b.regs 8 = .inr 4096 from h.divisor) (by norm_num)
  obtain ⟨c,run,out⟩ := consider_spec (s := b.set 11 (.inr (value d u)))
    (q := value d u) w h.zero cut acc rfl
  have f := Frame.scratch run {10} (by decide)
  have bump := exec_wordAdd (w := w) (dst := 3) ((f.reg 3 (by decide)).trans idx)
    ((f.reg 1 (by decide)).trans h.one) (by omega)
  rw [step]
  exact ⟨_,read.within.seq (div.within.seq (run.seq bump.within)),rfl,out⟩

end SC.Radii

import Applications.Cut.Nonuniform.Grid.Theory.Fold
import Applications.Cut.Nonuniform.Score.Pair

/-! All grid positions are field values. Only vertex indices and addresses
must fit into machine words. -/
namespace SC.Compressed
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
variable {n m w p q : ℕ} {s d : Scores.State} {k : Fin n → ℕ} {X : Fin n → ℚ}

structure Acc (s : Scores.State) (a : Stats) : Prop where
  stop : s.regs 11 = .inr a.stop
  high : s.regs 12 = .inr a.high
  low : s.regs 13 = .inr a.low
  ties : s.regs 14 = .inr a.ties

theorem Acc.keep {a : Stats} (h : Acc s a) {R : Set (Fin 28)} (f : Frame R ∅ s d)
    (free : 11 ∉ R ∧ 12 ∉ R ∧ 13 ∉ R ∧ 14 ∉ R) : Acc d a :=
  ⟨(f.reg 11 free.1).trans h.stop,(f.reg 12 free.2.1).trans h.high,
    (f.reg 13 free.2.2.1).trans h.low,(f.reg 14 free.2.2.2).trans h.ties⟩

def update : Block :=
  .branch (.test .lt ![10,16]) (takeMin 11 16)
    (.seq (takeMax 12 17) <| .seq (takeMin 13 17)
      (.branch (.test .lt ![16,10]) .skip (.op (.alu .add 14 ![14,7]))))

theorem update_spec (w : ℕ) {a : Stats} {t y x : ℚ} (h : Acc s a)
    (one : s.regs 7 = .inr 1) (th : s.regs 10 = .inr t) (idx : s.regs 16 = .inr y)
    (val : s.regs 17 = .inr x) :
    ∃ d, ExecWithin w update s d 9 ∧ Acc d (includeVertex a t y x) := by
  have test := lt_eval w th idx
  rw [includeVertex]
  split
  · rename_i gt
    obtain ⟨d,run,lo,fr⟩ := takeMin_spec w h.stop idx
    rw [min_comm] at lo
    exact ⟨d,⟨3,by decide,.branch_pos (test.trans (by simp [gt])) run⟩,
      lo,(fr.reg 12 (by decide)).trans h.high,(fr.reg 13 (by decide)).trans h.low,
      (fr.reg 14 (by decide)).trans h.ties⟩
  rename_i le
  rw [decide_eq_false le] at test
  obtain ⟨u,hi,hx,f⟩ := takeMax_spec w h.high val
  obtain ⟨d,lo,lx,g⟩ := takeMin_spec w ((f.reg 13 (by decide)).trans h.low)
    ((f.reg 17 (by decide)).trans val)
  rw [min_comm] at lx
  rw [max_comm] at hx
  have eq (i : Fin 28) (a : i ≠ 12) (b : i ≠ 13) : d.regs i = s.regs i :=
    (g.reg i b).trans (f.reg i a)
  have cmp := lt_eval w ((eq 16 (by decide) (by decide)).trans idx)
    ((eq 10 (by decide) (by decide)).trans th)
  have stop := (eq 11 (by decide) (by decide)).trans h.stop
  have count := (eq 14 (by decide) (by decide)).trans h.ties
  split
  · rename_i lt
    exact ⟨d,⟨7,by decide,.branch_neg test
        (hi.seq (lo.seq (.branch_pos (cmp.trans (by simp [lt])) .skip)))⟩,
      stop,(g.reg 12 (by decide)).trans hx,lx,count⟩
  · rename_i ge
    have bump := exec_add (w := w) (dst := 14) count ((eq 7 (by decide) (by decide)).trans one)
    exact ⟨_,⟨9,le_rfl,.branch_neg test
        (hi.seq (lo.seq (.branch_neg (cmp.trans (by simp [ge])) bump)))⟩,
      stop,(g.reg 12 (by decide)).trans hx,lx,rfl⟩

end SC.Compressed

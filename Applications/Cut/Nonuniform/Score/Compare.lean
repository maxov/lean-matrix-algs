import Applications.Cut.Nonuniform.Score.Count

/-! Keep the least (ratio, threshold). The flag protects both uninitialized
registers and ensures no sentinel bound on rational costs is needed. -/
namespace SC.Scores
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic MatrixAlgorithms.Dense
variable {n w p q r : ℕ} {C D : Fin n → Fin n → ℚ} {f : Fin n → ℚ} {s d : State} {t : ℚ}

def Saved (s : State) : Option Key → Prop
  | none => s.regs 16 = .inr 0
  | some k => s.regs 16 = .inr 1 ∧ s.regs 17 = .inr (ofLex k).1 ∧ s.regs 18 = .inr (ofLex k).2

theorem Saved.keep {k : Option Key} {R : Set (Fin 28)} (h : Saved s k) (a : Frame R ∅ s d)
    (spare : 16 ∉ R ∧ 17 ∉ R ∧ 18 ∉ R) : Saved d k := by
  cases k <;> simpa only [Saved,a.reg 16 spare.1,a.reg 17 spare.2.1,a.reg 18 spare.2.2] using h

def save : Block :=
  .seq (.op (.const 16 (.rational 1))) <| .seq (.op (.alu .add 17 ![19,8]))
    (.op (.alu .add 18 ![13,8]))

def compareKey : Block :=
  .branch (.test .lt ![8,16])
    (.branch (.test .lt ![19,17]) save
      (.branch (.test .lt ![17,19]) .skip (.branch (.test .lt ![13,18]) save .skip)))
    save

theorem compareKey_spec {k : Option Key} {x : ℚ} (w : ℕ) (old : Saved s k)
    (zero : s.regs 8 = .inr 0) (th : s.regs 13 = .inr t) (price : s.regs 19 = .inr x) :
    ∃ d, ExecWithin w compareKey s d 9 ∧ Saved d (choose k (toLex (x,t))) := by
  have put : ∃ d, Exec w save s d 3 ∧ Saved d (some (toLex (x,t))) := by
    refine ⟨_,thenDo 2 exec_one <| thenDo 1 (exec_add (by exact price) (by exact zero))
      (exec_add (by exact th) (by exact zero)),rfl,?_,?_⟩ <;> simp [Data.set]
  obtain ⟨d,run,ok⟩ := put
  cases k with
  | none =>
    have test := lt_eval (b := 16) (y := 0) w zero old
    exact ⟨d,⟨5,by decide,.branch_neg (test.trans (by simp)) run⟩,ok⟩
  | some b =>
    obtain ⟨hb,hx,ht⟩ := old
    have test := (lt_eval w zero hb).trans (show _ = some true by norm_num)
    have l := lt_eval w price hx
    have r := lt_eval w hx price
    have u := lt_eval w th ht
    rw [choose]
    by_cases low : x < (ofLex b).1
    · rw [min_eq_left (Prod.Lex.le_iff.mpr (Or.inl low))]
      exact ⟨d,⟨5,by decide,.branch_pos test (.branch_pos (l.trans (by simp [low])) run)⟩,ok⟩
    rw [decide_eq_false low] at l
    by_cases high : (ofLex b).1 < x
    · rw [min_eq_right (Prod.Lex.le_iff.mpr (Or.inl high))]
      exact ⟨s,⟨4,by decide,.branch_pos test (.branch_neg l
        (.branch_pos (r.trans (by simp [high])) .skip))⟩,hb,hx,ht⟩
    rw [decide_eq_false high] at r
    have eq := le_antisymm (not_lt.mp high) (not_lt.mp low)
    by_cases lower : t < (ofLex b).2
    · rw [min_eq_left (show toLex (x,t) ≤ b from Prod.Lex.le_iff.mpr (Or.inr ⟨eq,lower.le⟩))]
      exact ⟨d,⟨9,le_rfl,.branch_pos test (.branch_neg l (.branch_neg r
        (.branch_pos (u.trans (by simp [lower])) run)))⟩,ok⟩
    rw [min_eq_right (show b ≤ toLex (x,t) from Prod.Lex.le_iff.mpr (Or.inr ⟨eq.symm,not_lt.mp lower⟩))]
    exact ⟨s,⟨7,by decide,.branch_pos test (.branch_neg l (.branch_neg r
      (.branch_neg (u.trans (by simp [lower])) .skip)))⟩,hb,hx,ht⟩

def update : Block :=
  .branch (.test .lt ![8,15]) (.seq (.op (.alu .div 19 ![14,15])) compareKey) .skip

theorem update_spec {k : Option Key} (w : ℕ) (old : Saved s k)
    (zero : s.regs 8 = .inr 0) (th : s.regs 13 = .inr t)
    (cap : s.regs 14 = .inr (rationalCutCost C (rationalAbove f t)))
    (dem : s.regs 15 = .inr (rationalCutCost D (rationalAbove f t))) :
    ∃ d, ExecWithin w update s d 11 ∧ Saved d (next C D f k t) := by
  have test := lt_eval w zero dem
  rw [next]
  split
  · rename_i yes
    have div := exec_div (w := w) (dst := 19) cap dem yes.ne'
    obtain ⟨d,run,ok⟩ := compareKey_spec w
      (old.keep (Frame.scratch div.within {19} (by decide)) (by decide))
      zero th (x := rationalCutCost C (rationalAbove f t) /
        rationalCutCost D (rationalAbove f t)) rfl
    exact ⟨d,.branch_pos (test.trans (by simp [yes])) (div.within.seq run),ok⟩
  · rename_i no
    exact ⟨s,⟨2,by decide,.branch_neg (test.trans (by simp [no])) .skip⟩,old⟩

end SC.Scores

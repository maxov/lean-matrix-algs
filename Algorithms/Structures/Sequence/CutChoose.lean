module
public import Algorithms.Structures.Sequence.CutSiblings

/-! Use the first two cumulative counts to choose a child.
Equality selects the child on the left of the boundary. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathCut
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode Spine
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : Spine.State} {x y z : Tree α h} {xs ys : List α}
variable {i j : ℕ} {r l : Rope α} {part : Partition α h}

def subtract (n : Fin 40) : Code real 40 := .op (.alu .wordSub 34 ![34,n])

def choose : Code real 40 :=
  .branch (belowLength 6 34)
    (.branch (belowLength 0 5)
      (.branch (belowLength 8 34)
        (.seq (subtract 8) groupLeft)
        (.seq (subtract 6) (select 3 5 4)))
      (.seq (subtract 6) (select 3 0 4)))
    (.branch (belowLength 0 5) groupRight (select 0 4 3))

theorem small (ok : Ready w b a g s) (len : x.items.length < 2^b) : x.count < 2^w := by
  rw [← x.length]
  exact len.trans_le (Nat.pow_le_pow_right (by decide) ok.arena.wide)

theorem packed (len : x.items.length < 2^b) : Sized b (Rope.pack x) := by
  simpa only [Sized,Rope.keys,List.length_map,Rope.items_pack] using len

theorem skip_pos (s : Spine.State) (v : ℕ) (n : Fin 40) (hn : fixed n) :
    (s.set 34 (.inl v)).regs n = s.regs n := by
  unfold fixed at hn
  simp [Data.set,show n ≠ 34 by omega]

theorem choose_two (ok : Ready w b a g s) (ht : h < b) (hx : Holds a g s x) (hy : Holds a g s y)
    (xp : s.regs 3 = .inl (address a x)) (yp : s.regs 4 = .inl (address a y))
    (empty : s.regs 5 = .inl 0) (pos : s.regs 34 = .inl i) (fit : i < 2^w)
    (count : s.regs 6 = .inl x.count) (sx : x.items.length < 2^b) (sy : y.items.length < 2^b) :
    ∃ t, ExecWithin w choose s t 112 ∧ Selected w b a g g s t ((Branch.two x y).partition i) := by
  have cmp := wordLt_eval (small ok sx) fit count pos
  have no := wordLt_eval (Nat.two_pow_pos w) (Nat.two_pow_pos w)
    (show s.regs 0 = _ from ok.init.setup.zero) empty
  have se : Sized b (Rope.empty : Rope α) := Nat.two_pow_pos _
  rw [Branch.partition]
  split
  next le =>
    obtain ⟨t,e,out⟩ := select_spec (l := .empty) (r := .pack y) (j := 0) ok hx ht trivial
      hy se (packed sy) (by decide) ok.init.setup.zero yp xp pos
    exact ⟨t,⟨7,by decide,.branch_neg (cmp.trans (by simp [not_lt.mpr le]))
      (.branch_neg (no.trans (by simp)) e)⟩,out⟩
  next gt =>
    have lt := lt_of_not_ge gt
    have sub := exec_wordSub (dst := 34) pos count fit lt.le
    have ready := startCall ok 34 (by decide) (by decide) (i-x.count)
    obtain ⟨t,e,out⟩ := select_spec (l := .pack x) (r := .empty) (j := 3) (k := 0) (n := 4)
      (i := i-x.count) ready (hy.frame rfl) ht (hx.frame rfl) trivial (packed sx) se
      (by decide) xp ok.init.setup.zero yp rfl
    exact ⟨t,⟨7,by decide,.branch_pos (cmp.trans (by simp [lt]))
      (.branch_neg (no.trans (by simp)) (sub.seq e))⟩,out.before_step rfl (skip_pos _ _)⟩

theorem choose_three [DecidableEq α] (ok : Ready w b a g s) (ht : h < b)
    (hx : Holds a g s x) (hy : Holds a g s y) (hz : Holds a g s z)
    (xp : s.regs 3 = .inl (address a x)) (yp : s.regs 4 = .inl (address a y))
    (zp : s.regs 5 = .inl (address a z)) (pos : s.regs 34 = .inl i) (fit : i < 2^w)
    (count : s.regs 6 = .inl x.count) (total : s.regs 8 = .inl (x.count+y.count))
    (nd : (x.keys++(y.keys++z.keys)).Nodup)
    (len : (x.items++(y.items++z.items)).length < 2^b) :
    ∃ t f, ExecWithin w choose s t 112 ∧
      Selected w b a g f s t ((Branch.three x y z).partition i) := by
  rw [List.length_append,List.length_append] at len
  have size : x.count+y.count < 2^w := by
    rw [← x.length,← y.length]
    exact lt_of_lt_of_le (by omega : x.items.length+y.items.length < 2^b)
      (Nat.pow_le_pow_right (by decide) ok.arena.wide)
  have cmp := wordLt_eval (by omega : x.count < 2^w) fit count pos
  have cmp₂ := wordLt_eval size fit total pos
  obtain ⟨positive,room⟩ := address_fit ok.arena ht z
  have yes := (wordLt_eval (Nat.two_pow_pos w) room
    (show s.regs 0 = _ from ok.init.setup.zero) zp).trans
    (by simp [positive] : some (decide (0 < address a z)) = some true)
  rw [Branch.partition]
  split
  next le =>
    obtain ⟨t,f,e,out⟩ := groupRight_spec ok ht hx hy hz xp yp zp pos nd
      (by rw [List.length_append]; omega)
    exact ⟨t,f,⟨109,by decide,.branch_neg (cmp.trans (by simp [not_lt.mpr le]))
      (.branch_pos yes e)⟩,out⟩
  next gt =>
    have lt := lt_of_not_ge gt
    have past := cmp.trans (by simp [lt] : some (decide (x.count < i)) = some true)
    split
    next le =>
      have sub := exec_wordSub (dst := 34) pos count fit lt.le
      have ready := startCall ok 34 (by decide) (by decide) (i-x.count)
      obtain ⟨t,e,out⟩ := select_spec (l := .pack x) (r := .pack z) (j := 3) (k := 5) (n := 4)
        (i := i-x.count) ready (hy.frame rfl) ht (hx.frame rfl) (hz.frame rfl)
        (packed (by omega)) (packed (by omega)) (by decide) xp zp yp rfl
      have no : ¬x.count+y.count < i := by omega
      exact ⟨t,g,⟨8,by decide,.branch_pos past (.branch_pos yes
        (.branch_neg (cmp₂.trans (by simp [no])) (sub.seq e)))⟩,out.before_step rfl (skip_pos _ _)⟩
    next gt' =>
      have more : x.count+y.count < i := by omega
      have sub := exec_wordSub (dst := 34) pos total fit more.le
      have ready := startCall ok 34 (by decide) (by decide) (i-(x.count+y.count))
      obtain ⟨t,f,e,out⟩ := groupLeft_spec (i := i-(x.count+y.count)) (x := x) (y := y) (z := z)
        ready ht (hx.frame rfl) (hy.frame rfl) (hz.frame rfl) xp yp zp rfl nd
        (by rw [List.length_append]; omega)
      rw [Nat.sub_sub]
      exact ⟨t,f,⟨110,by decide,.branch_pos past (.branch_pos yes
        (.branch_pos (cmp₂.trans (by simp [more])) (sub.seq e)))⟩,out.before_step rfl (skip_pos _ _)⟩

end RAMLib.Algebraic.PathCut

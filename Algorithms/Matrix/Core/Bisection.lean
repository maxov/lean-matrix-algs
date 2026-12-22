import Algorithms.Matrix.Core.Memory
import Algorithms.Machine.Memory.Scratch
import CslibFrontier.Algorithms.Lean.Query.BinarySearch

/-! Bisection of real keys. The regular grid mode synthesizes key j+1 by a word
conversion. The other mode reads a sorted array. Both return Frontier's lowerBound. -/
namespace MatrixAlgorithms.Bisection
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open Cslib.Algorithms.Lean
noncomputable section

def probe (grid : Bool) : Block :=
  if grid then .op (.alu .toField 12 ![11]) else loadAt 12 12 6 10

def half (grid : Bool) : Block :=
  .seq (.op (.alu .wordAdd 10 ![8,9])) <|
  .seq (.op (.alu .wordDiv 10 ![10,14])) <|
  .seq (.op (.alu .wordAdd 11 ![10,1])) <|
  .seq (probe grid) <|
    .branch (.test .lt ![13,12]) (.op (.copy 9 10)) (.op (.copy 8 11))

def search (grid : Bool) : Block :=
  .seq (.op (.const 8 (.word 0))) <|
  .seq (.op (.alu .wordSub 9 ![2,1])) <|
  .seq (.op (.const 14 (.word 2))) <|
    .loop (belowLength 8 9) (half grid)

def Keys (grid : Bool) (w n : ℕ) (g : ℕ → ℝ) (s : D) : Prop :=
  if grid then ∀ i, i < n → g i = ((i+1 : ℕ) : ℝ)
  else ∃ p, s.regs 6 = .inl p ∧ p+n ≤ 2^w ∧ ∀ i, i < n → s.mem (p+i) = .inr (g i)

def test (g : ℕ → ℝ) (x : ℝ) (j : ℕ) := decide (g j ≤ x)

variable {w n m lo hi : ℕ} {grid : Bool} {g : ℕ → ℝ} {x : ℝ} {s d : D}

theorem Keys.keep (h : Keys grid w n g s) (ptr : d.regs 6 = s.regs 6) (mem : d.mem = s.mem) :
    Keys grid w n g d := by
  unfold Keys at *
  rw [ptr,mem]
  exact h

theorem probe_spec (h : Keys grid w n g s) (fit : n < 2^w) (lt : m < n)
    (mid : s.regs 10 = .inl m) (next : s.regs 11 = .inl (m+1)) :
    ExecWithin w (probe grid) s (s.set 12 (.inr (g m))) 2 := by
  cases grid
  · obtain ⟨p,ptr,room,v⟩ := (show ∃ p, s.regs 6 = .inl p ∧ p+n ≤ 2^w ∧
      ∀ i, i < n → s.mem (p+i) = .inr (g i) from h)
    simpa [Data.set,probe] using (exec_loadFieldAt (dst := 12) (tmp := 12) ptr mid
      (by omega : p+m < 2^w) (v m lt)).within
  · have eq : ∀ i, i < n → g i = ((i+1 : ℕ) : ℝ) := h
    rw [eq m lt]
    exact (exec_toField next (by omega : m+1 < 2^w)).within.mono (by decide)

structure Ready (grid : Bool) (w n : ℕ) (g : ℕ → ℝ) (x : ℝ) (s : D) : Prop where
  keys : Keys grid w n g s
  one : s.regs 1 = .inl 1
  two : s.regs 14 = .inl 2
  target : s.regs 13 = .inr x

theorem half_spec (h : Ready grid w n g x s) (l : s.regs 8 = .inl lo) (r : s.regs 9 = .inl hi)
    (lt : lo < hi) (top : hi < n) (fit : 2*n < 2^w) :
    let m := (lo+hi)/2
    ∃ t, ExecWithin w (half grid) s t 8 ∧ Ready grid w n g x t ∧
      t.regs 8 = .inl (if test g x m then m+1 else lo) ∧
      t.regs 9 = .inl (if test g x m then hi else m) := by
  let m := (lo+hi)/2
  have high : m < hi := by unfold m; omega
  let a := s.set 10 (.inl (lo+hi))
  let b := a.set 10 (.inl m)
  let c := b.set 11 (.inl (m+1))
  let d := c.set 12 (.inr (g m))
  have add := exec_wordAdd (dst := 10) l r (by omega : lo+hi < 2^w)
  have div := exec_wordDiv (s := a) (dst := 10) (a := 10) (b := 14)
    (i := lo+hi) (j := 2) rfl h.two (by omega : lo+hi < 2^w) (by omega) (by decide)
  have inc := exec_wordAdd (x := b) (dst := 11) (a := 10) (b := 1) (u := m) (v := 1)
    rfl h.one (by omega : m+1 < 2^w)
  have read := probe_spec (s := c) (h.keys.keep rfl rfl) (by omega) (high.trans top) rfl rfl
  have cmp := lt_eval (s := d) (a := 13) (b := 12) (x := x) (y := g m) w h.target rfl
  dsimp only
  by_cases sm : x < g m
  · have mv := exec_copy (s := d) (dst := 9) (a := 10) (n := m) rfl (by omega : m < 2^w)
    refine ⟨_,add.within.seq (div.within.seq (inc.within.seq (read.seq
      (.branch_pos (cmp.trans (by simp [sm])) (mv.within.mono (show 1 ≤ 2 by decide)))))),
      ⟨h.keys.keep rfl rfl,h.one,h.two,h.target⟩,?_,?_⟩
    · unfold m at sm
      simpa only [test,decide_eq_true_eq,ite_eq_right sm.not_ge] using
        (show (d.set 9 (.inl m)).regs 8 = .inl lo from l)
    · unfold m at sm
      simp only [test,decide_eq_true_eq,ite_eq_right sm.not_ge]; rfl
  have mv := exec_copy (s := d) (dst := 8) (a := 11) (n := m+1) rfl (by omega : m+1 < 2^w)
  refine ⟨_,add.within.seq (div.within.seq (inc.within.seq (read.seq
    (.branch_neg (cmp.trans (by simp [sm])) mv.within)))),
    ⟨h.keys.keep rfl rfl,h.one,h.two,h.target⟩,?_,?_⟩
  · unfold m at sm
    simp only [test,decide_eq_true_eq,ite_eq_left (le_of_not_gt sm)]; rfl
  · unfold m at sm
    simp only [test,decide_eq_true_eq,ite_eq_left (le_of_not_gt sm)]; exact r

theorem loop_spec (h : Ready grid w n g x s) (l : s.regs 8 = .inl lo) (r : s.regs 9 = .inl hi)
    (range : lo ≤ hi) (top : hi < n) (fit : 2*n < 2^w) (k : ℕ) (span : hi+1 ≤ lo+2^k) :
    ∃ t, ExecWithin w (.loop (belowLength 8 9) (half grid)) s t (10*k+2) ∧
      t.regs 8 = .inl (lowerBound (test g x) lo hi) := by
  induction k generalizing lo hi s with
  | zero =>
    simp only [pow_zero] at span
    rw [lowerBound_of_le _ (by omega : hi ≤ lo)]
    have cmp := wordLt_eval (by omega : lo < 2^w) (by omega : hi < 2^w) l r
    exact ⟨s,.loop_exit (cmp.trans (by simp [show ¬lo < hi by omega])),l⟩
  | succ k ih =>
    have cmp := wordLt_eval (by omega : lo < 2^w) (by omega : hi < 2^w) l r
    by_cases lt : lo < hi
    case neg =>
      rw [lowerBound_of_le _ (by omega : hi ≤ lo)]
      exact ⟨s,⟨2,by omega,.loop_exit (cmp.trans (by simp [lt]))⟩,l⟩
    rw [pow_succ] at span
    obtain ⟨d,step,hd,left,right⟩ := half_spec h l r lt top fit
    rw [lowerBound,dite_eq_left lt]
    have recur := ih hd left right
    suffices ∃ t, ExecWithin w (.loop (belowLength 8 9) (half grid)) d t (10*k+2) ∧
        t.regs 8 = .inl (if test g x ((lo+hi)/2) then
          lowerBound (test g x) ((lo+hi)/2+1) hi else lowerBound (test g x) lo ((lo+hi)/2)) by
      obtain ⟨t,tail,out⟩ := this
      rw [show 10*(k+1)+2 = 8+(10*k+2)+2 by omega]
      exact ⟨_,.loop_iter (cmp.trans (by simp [lt])) step tail,out⟩
    split <;> rename_i q <;> simp only [q,Bool.false_eq_true,ite_true,ite_false] at recur <;>
      exact recur (by omega) (by omega) (by omega)

/-- The final key is a sentinel and need not be probed. A singleton takes five steps. -/
theorem search_spec (keys : Keys grid w n g s) (one : s.regs 1 = .inl 1)
    (len : s.regs 2 = .inl n) (target : s.regs 13 = .inr x) (pos : 0 < n)
    (fit : 2*n < 2^w) :
    ∃ t, ExecWithin w (search grid) s t (10*Nat.clog 2 n+5) ∧
      t.regs 8 = .inl (lowerBound (test g x) 0 (n-1)) ∧
      Frame {i | 8 ≤ i ∧ i ≤ 14} ∅ s t := by
  let a := s.set 8 (.inl 0)
  let b := a.set 9 (.inl (n-1))
  let c := b.set 14 (.inl 2)
  have ready : Ready grid w n g x c := ⟨keys.keep rfl rfl,one,rfl,target⟩
  have span := Nat.le_pow_clog Nat.one_lt_two n
  obtain ⟨t,loop,out⟩ := loop_spec ready (lo := 0) (hi := n-1) rfl rfl (by omega)
    (by omega) fit (Nat.clog 2 n) (by omega)
  have run : ExecWithin w (search grid) s t (10*Nat.clog 2 n+5) := by
    rw [show 10*Nat.clog 2 n+5 = 1+(1+(1+(10*Nat.clog 2 n+2))) by omega]
    exact (exec_word (Nat.two_pow_pos w)).within.seq
      ((exec_wordSub (s := a) (a := 2) (b := 1) (i := n) (j := 1) len one (by omega) pos).within.seq
        ((exec_word (by omega : 2 < 2^w)).within.seq loop))
  exact ⟨_,run,out,Frame.scratch run _ (by cases grid <;> decide)⟩

/-- Identify the returned index by the exact cut, allowing ties on the left. -/
theorem locate {i : Fin n} (keys : Keys grid w n g s) (one : s.regs 1 = .inl 1)
    (len : s.regs 2 = .inl n) (target : s.regs 13 = .inr x) (fit : 2*n < 2^w)
    (cut : ∀ j, j < n → (x < g j ↔ i.val ≤ j)) :
    ∃ t, ExecWithin w (search grid) s t (10*Nat.clog 2 n+5) ∧ t.regs 8 = .inl i.val ∧
      Frame {j | 8 ≤ j ∧ j ≤ 14} ∅ s t := by
  obtain ⟨t,run,out,f⟩ := search_spec keys one len target (Nat.zero_lt_of_lt i.isLt) fit
  refine ⟨_,run,?_,f⟩
  have eq (j : ℕ) (hj : j < n) : test g x j = true ↔ j < i.val := by
    simp only [test,decide_eq_true_eq,← not_lt,cut j hj,not_not]
  have spec := lowerBound_spec (test g x) (lo := 0) (hi := n-1)
    (fun a b _ le hb h => (eq a (by omega)).mpr (le.trans_lt ((eq b (by omega)).mp h)))
  let k := lowerBound (test g x) 0 (n-1)
  have e : k = i.val := by
    obtain ⟨_,bound,left,right⟩ := spec
    apply le_antisymm
    · by_contra! h
      exact lt_irrefl _ ((eq _ i.isLt).mp (left _ (Nat.zero_le _) h))
    · by_contra! h
      have bad := right k le_rfl (by omega)
      rw [(eq k (by omega)).mpr h] at bad
      contradiction
  exact out.trans (congrArg Sum.inl e)

end
end MatrixAlgorithms.Bisection

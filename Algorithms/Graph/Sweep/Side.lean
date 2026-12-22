import Algorithms.Graph.Sweep.Select

namespace GraphAlgorithms.Sweep
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
variable {n m w i j k p : ℕ} {G : Graph n m} {x : Vec n} {π : Order n} {s d t : D}

/-- Initialize the membership bit for the suffix, then replace it for
ranks below k. Flipping exchanges the two real constants. -/
def mark (flip : Bool) : Block :=
  .seq (loadAt 9 10 5 3) <| .seq (.op (.const 8 (.rational (if flip then 1 else 0)))) <|
    .branch (belowLength 9 17) (.op (.const 8 (.rational (if flip then 0 else 1)))) .skip

theorem mark_spec (flip : Bool) (rank : s.regs 5 = .inl p) (winner : s.regs 17 = .inl k)
    (idx : s.regs 3 = .inl i) (cell : s.mem (p+i) = .inl j)
    (fit : p+i < 2^w) (fj : j < 2^w) (fk : k < 2^w) :
    ∃ d, Exec w (mark flip) s d 5 ∧
      d.regs 8 = .inr (if (if flip then ¬ j < k else j < k) then 1 else 0) ∧
      d.regs 3 = .inl i ∧ Keep s d ∧ d.mem = s.mem := by
  have read := exec_loadWordAt (dst := 9) (tmp := 10) rank idx fit fj cell
  let u := (s.set 10 (.inl (p+i))).set 9 (.inl j)
  have test (v : ℝ) := wordLt_eval (s := u.set 8 (.inr v)) (idx := 9) (len := 17) fj fk rfl winner
  by_cases lt : j < k
  · cases flip
    case' false => refine ⟨_,read.seq (exec_zero.seq (.branch_pos ((test 0).trans (by simp [lt])) exec_one)),
        by simp [Data.set,lt],idx,?_,rfl⟩
    case' true => refine ⟨_,read.seq (exec_one.seq (.branch_pos ((test 1).trans (by simp [lt])) exec_zero)),
        by simp [Data.set,lt],idx,?_,rfl⟩
    all_goals
      intro a ha
      obtain ⟨_,b,c,f,_⟩ := protected_ne ha
      simp [Data.set,b,c,f]
  · cases flip
    case' false => refine ⟨_,read.seq (exec_zero.seq (.branch_neg ((test 0).trans (by simp [lt])) .skip)),
        by simp [Data.set,lt],idx,?_,rfl⟩
    case' true => refine ⟨_,read.seq (exec_one.seq (.branch_neg ((test 1).trans (by simp [lt])) .skip)),
        by simp [Data.set,lt],idx,?_,rfl⟩
    all_goals
      intro a ha
      obtain ⟨_,b,c,f,_⟩ := protected_ne ha
      simp [Data.set,b,c,f]

def writeSide : Block :=
  .seq (.op (.alu .wordAdd 10 ![17,17])) <|
  .seq (.op (.copy 2 14)) <| .seq (.op (.copy 4 15)) <|
  .branch (belowLength 14 10) (update (mark true)) (update (mark false))

theorem writeSide_spec (space : Space w n m) (h : Args n m s)
    (r : Tournament.Ranks (vertices n m) π s) (winner : s.regs 17 = .inl k) (hk : k < n) :
    ∃ t, ExecWithin w writeSide s t (10*n+8) ∧ Holds t (vertices n m) (Cut.indicator (side π k)) ∧
      t.regs 1 = .inl 1 ∧ t.regs 2 = .inl n ∧ t.regs 4 = .inl (vertices n m) ∧
      t.regs 16 = .inl (scores m) ∧ Outside s t (vertices n m) n := by
  have off := positions (n := n) (m := m)
  have room := space.2
  have fit : n < 2^w := by omega
  have twice := exec_wordAdd (dst := 10) winner winner (by omega : k+k < 2^w)
  let v := s.set 10 (.inl (k+k))
  have len := exec_copy (s := v) (a := 14) (dst := 2) h.rows fit
  have base := exec_copy (s := v.set 2 (.inl n)) (a := 15) (dst := 4) h.order
    (by omega : vertices n m < 2^w)
  let u := (v.set 2 (.inl n)).set 4 (.inl (vertices n m))
  have low : Bounds u n := ⟨h.one,rfl⟩
  have dst : u.regs 4 = .inl (vertices n m) := rfl
  have test := wordLt_eval (s := u) (idx := 14) (len := 10)
    fit (by omega : k+k < 2^w) h.rows rfl
  let flip := decide (n < k+k)
  obtain ⟨t,run,_,data,save,rest⟩ := update_spec (element := mark flip) (b := 5)
    (v := Cut.indicator (side π k)) low dst fit (by omega) rfl (by
      intro j d g
      have ranks' : d.regs 5 = .inl (ranks n m) := (g.keep 5 (by decide)).trans h.rank
      have best : d.regs 17 = .inl k := (g.keep 17 (by decide)).trans winner
      obtain ⟨e,step,val,idx,keep,mem⟩ := mark_spec flip ranks' best g.idx
        ((g.rest _ (by omega)).trans (r.rank j)) (by omega : ranks n m+j.val < 2^w)
        ((π.symm j).isLt.trans fit) (hk.trans fit)
      refine ⟨_,step,?_,idx,keep,mem⟩
      rw [val]
      by_cases b : n < k+k <;> simp [flip,side,Cut.indicator,b])
  have branch : ExecWithin w (.branch (belowLength 14 10)
      (update (mark true)) (update (mark false))) u t (10*n+5) := by
    by_cases b : n < k+k
    · rw [show flip = true from decide_eq_true b] at run
      exact ⟨_,by omega,.branch_pos (test.trans (by simp [b])) run⟩
    · rw [show flip = false from decide_eq_false b] at run
      exact ⟨_,by omega,.branch_neg (test.trans (by simp [b])) run⟩
  exact ⟨_,(twice.within.seq (len.within.seq (base.within.seq branch))).mono (by omega),data,
    (save 1 (by decide)).trans h.one,(save 2 (by decide)).trans low.len,
    (save 4 (by decide)).trans dst,(save 16 (by decide)).trans h.key,rest⟩


end
end GraphAlgorithms.Sweep

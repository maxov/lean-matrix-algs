import Applications.Cut.Nonuniform.Mesh.Layout

/-! Each inner ball is evaluated by a sum and a count. The checked
quotient also implements the mean of the empty ball. -/
namespace SC.MeshRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n w : ℕ} {s a b : Scores.State} {d : Fin n → Fin n → ℚ} {v : Fin n → ℚ}
    {r : ℚ} {x : Fin n}

def read : Block := .seq (loadAt 16 16 19 15) (loadAt 20 20 10 15)

def accept : Block :=
  .branch (.test .lt ![13,16]) .skip
    (.seq (.op (.alu .add 17 ![20,17])) (.op (.alu .add 18 ![18,7])))

def step : Block := .seq read (.seq accept (.op (.alu .wordAdd 15 ![15,1])))

def start : Block :=
  .seq (.op (.alu .wordMul 19 ![2,3])) <| .seq (.op (.alu .wordAdd 19 ![9,19])) <|
  .seq (.op (.const 15 (.word 0))) <| .seq (.op (.const 17 (.rational 0)))
    (.op (.const 18 (.rational 0)))

def mean : Block :=
  .seq start <| .seq (.loop (belowLength 15 2) step) (checkedDiv 17 18 20)

structure Totals (s : Scores.State) (S : Finset (Fin n)) (v : Fin n → ℚ) : Prop where
  sum : s.regs 17 = .inr (∑ y ∈ S, v y)
  count : s.regs 18 = .inr (S.card : ℚ)

theorem accept_spec (z y : Fin n) (h : Ready s w d v r x)
    (cur : Totals s (within d r z y.val) v)
    (dist : s.regs 16 = .inr (d z y)) (val : s.regs 20 = .inr (v y)) :
    ∃ a, ExecWithin w accept s a 4 ∧ Totals a (within d r z (y.val+1)) v := by
  have test := lt_eval w h.bound dist
  rw [within_step]
  split
  · rename_i yes
    have no : y ∉ within d r z y.val := by simp [within]
    rw [decide_eq_false yes.not_gt] at test
    refine ⟨_,⟨4,le_rfl,.branch_neg (n := 2) test
      (thenDo 1 (exec_add val cur.sum) (exec_add (x := ((within d r z y.val).card : ℚ))
        (y := 1) (by exact cur.count) (by exact h.unit)))⟩,?_,?_⟩
    · rw [Finset.sum_insert no]; rfl
    · rw [Finset.card_insert_of_notMem no,Nat.cast_add,Nat.cast_one]; rfl
  · rename_i no
    rw [decide_eq_true (not_le.mp no)] at test
    exact ⟨s,⟨1,by decide,.branch_pos test .skip⟩,cur⟩

def meanCost (n : ℕ) := 5+((n*(9+2)+2)+4)

theorem mean_spec (z : Fin n) (h : Ready s w d v r x) (idx : s.regs 3 = .inl z.val) :
    ∃ a, ExecWithin w mean s a (meanCost n) ∧ a.regs 17 = .inr (means d r v z) ∧
      Frame {15,16,17,18,19,20} ∅ s a := by
  have fit := h.fits z z
  have room := h.vec.fit
  unfold row at fit
  let I (i : ℕ) (a : Scores.State) := Ready a w d v r x ∧ a.regs 19 = .inl (row z) ∧
    a.regs 15 = .inl i ∧ Totals a (within d r z i) v
  have header : ∃ u, Exec w start s u 5 ∧ u.regs 19 = .inl (row z) ∧
      u.regs 15 = .inl 0 ∧ u.regs 17 = .inr 0 ∧ u.regs 18 = .inr 0 :=
    ⟨_,thenDo 4 (exec_wordMul h.len idx (by omega) (by omega) (by omega)) <|
      thenDo 3 (exec_wordAdd (u := table n) (v := n*z.val) (by exact h.mat) rfl (by omega)) <|
      thenDo 2 (exec_word (Nat.two_pow_pos _)) (exec_zero.seq exec_zero),rfl,rfl,rfl,rfl⟩
  obtain ⟨u,init,ptr,zero,c,e⟩ := header
  have base : I 0 u := by
    refine ⟨h.keep (Frame.scratch init.within {15,17,18,19} (by decide)) (by decide),ptr,zero,?_,?_⟩
    · simpa [within] using c
    · simpa [within] using e
  have iter (i : ℕ) (a : Scores.State) (inv : I i a) (lt : i < n) :
      ∃ b, ExecWithin w step a b 9 ∧ I (i+1) b := by
    obtain ⟨live,base,atIndex,cur⟩ := inv
    let y : Fin n := ⟨i,lt⟩
    have readSpec : ∃ b, Exec w read a b 4 ∧ b.regs 16 = .inr (d z y) ∧ b.regs 20 = .inr (v y) :=
      ⟨_,thenDo 2 (exec_loadFieldAt base atIndex (live.fits z y) (live.cell z y))
        (exec_loadFieldAt (by exact live.src) (by exact atIndex) (by omega) (live.vec.cell y)),rfl,rfl⟩
    obtain ⟨b,get,dy,vy⟩ := readSpec
    have f := Frame.scratch get.within {16,20} (by decide)
    obtain ⟨t,useY,out⟩ := accept_spec z y (live.keep f (by decide))
      ⟨(f.reg 17 (by decide)).trans cur.sum,(f.reg 18 (by decide)).trans cur.count⟩ dy vy
    have g := Frame.scratch useY {17,18} (by decide)
    have bump := exec_wordAdd (dst := 15)
      ((g.reg 15 (by decide)).trans ((f.reg 15 (by decide)).trans atIndex))
      ((g.reg 1 (by decide)).trans ((f.reg 1 (by decide)).trans live.one))
      (show i+1 < 2^w by omega)
    have run : ExecWithin w step a (t.set 15 (.inl (i+1))) 9 := get.within.seq (useY.seq bump.within)
    have fr := Frame.scratch run {15,16,17,18,20} (by decide)
    exact ⟨_,run,live.keep fr (by decide),(fr.reg 19 (by decide)).trans base,rfl,out.sum,out.count⟩
  obtain ⟨a,loop,_,_,_,tot⟩ := scan 15 2 (show n < 2^w by omega) I
    (fun _ _ a => ⟨a.2.2.1,a.1.len⟩) base iter
  rw [within_end] at tot
  obtain ⟨b,div,out,_,_⟩ := checkedDiv_spec (flag := 20) w tot.sum tot.count (by decide) (by decide)
  have run : ExecWithin w mean s b (meanCost n) := init.within.seq (loop.seq div.within)
  exact ⟨b,run,out,Frame.scratch run _ (by decide)⟩

end SC.MeshRAM

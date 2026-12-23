import Applications.Cut.Nonuniform.Grid.Update

/-! Scan one event against the arrays of entry indices and inner means. -/
namespace SC.Compressed
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
variable {n m w p q : ℕ} {s d : Scores.State} {k : Fin n → ℕ} {X : Fin n → ℚ}

structure Arrays (s : Scores.State) (w p q m : ℕ) (k : Fin n → ℕ) (X : Fin n → ℚ) : Prop where
  one : s.regs 1 = .inl 1
  len : s.regs 2 = .inl n
  entry : s.regs 4 = .inl p
  value : s.regs 5 = .inl q
  mesh : s.regs 6 = .inr m
  unit : s.regs 7 = .inr 1
  two : s.regs 8 = .inr 2
  keys : ArrayAt s w p (fun j => (k j : ℚ))
  data : ArrayAt s w q X

theorem Arrays.keep {R : Set (Fin 28)} (h : Arrays s w p q m k X) (fr : Frame R ∅ s d)
    (safe : ∀ i, i ∈ R → i = 3 ∨ 9 ≤ i) : Arrays d w p q m k X := by
  have eq (i : Fin 28) (hi : i ≠ 3 ∧ i < 9) : d.regs i = s.regs i :=
    fr.reg i (fun bad => (safe i bad).elim hi.1 hi.2.not_ge)
  exact ⟨(eq 1 (by decide)).trans h.one,(eq 2 (by decide)).trans h.len,
    (eq 4 (by decide)).trans h.entry,(eq 5 (by decide)).trans h.value,
    (eq 6 (by decide)).trans h.mesh,(eq 7 (by decide)).trans h.unit,
    (eq 8 (by decide)).trans h.two,h.keys.keep fr.mem_eq,h.data.keep fr.mem_eq⟩

def beginScan : Block :=
  .seq (.op (.const 15 (.word 0))) <| .seq (.op (.const 14 (.rational 0))) <|
  .seq (.op (.alu .add 11 ![6,14])) <| .seq (loadAt 12 12 5 3) (.op (.alu .add 13 ![12,14]))

def read : Block := .seq (loadAt 16 16 4 15) (loadAt 17 17 5 15)
def scanStep : Block := .seq read (.seq update (.op (.alu .wordAdd 15 ![15,1])))
def collect : Block := .seq beginScan (.loop (belowLength 15 2) scanStep)

theorem collect_spec (i : Fin n) (h : Arrays s w p q m k X)
    (idx : s.regs 3 = .inl i.val) (t : s.regs 10 = .inr (k i : ℚ)) :
    ∃ d, ExecWithin w collect s d (6+(n*(14+2)+2)) ∧ Acc d (stats k m X i (seen n n)) := by
  have fit := h.data.fit
  have start : ∃ u, Exec w beginScan s u 6 ∧ Acc u (stats k m X i (seen n 0)) ∧
      u.regs 15 = .inl 0 := by
    rw [init]
    refine ⟨_,thenDo 5 (exec_word (Nat.two_pow_pos _)) <| thenDo 4 exec_zero <|
      thenDo 3 (exec_add (x := (m : ℚ)) (y := 0) (by exact h.mesh) rfl) <|
      thenDo 1 (exec_loadFieldAt (by exact h.value) (i := i.val) (by exact idx) (by omega)
        (h.data.cell i)) (exec_add (x := X i) (y := 0) rfl rfl),⟨?_,rfl,?_,rfl⟩,rfl⟩ <;>
        simp [Data.set]
  obtain ⟨u,run,acc,zero⟩ := start
  have fr := Frame.scratch run.within {11,12,13,14,15} (by decide)
  let I (j : ℕ) (a : Scores.State) := Arrays a w p q m k X ∧ a.regs 10 = .inr (k i : ℚ) ∧
    a.regs 15 = .inl j ∧ Acc a (stats k m X i (seen n j))
  have base : I 0 u := ⟨h.keep fr (by decide),(fr.reg 10 (by decide)).trans t,zero,acc⟩
  have iter (j : ℕ) (a : Scores.State) (inv : I j a) (lt : j < n) :
      ∃ b, ExecWithin w scanStep a b 14 ∧ I (j+1) b := by
    obtain ⟨arr,th,ptr,cur⟩ := inv
    let l : Fin n := ⟨j,lt⟩
    have room := h.keys.fit
    have load : ∃ b, Exec w read a b 4 ∧ b.regs 16 = .inr (k l : ℚ) ∧ b.regs 17 = .inr (X l) :=
      ⟨_,thenDo 2 (exec_loadFieldAt arr.entry ptr (by omega) (arr.keys.cell l))
        (exec_loadFieldAt (by exact arr.value) (by exact ptr) (by omega) (arr.data.cell l)),rfl,rfl⟩
    obtain ⟨b,get,y,x⟩ := load
    have f := Frame.scratch get.within {16,17} (by decide)
    obtain ⟨v,put,hv⟩ := update_spec w (cur.keep f (by decide))
      ((f.reg 7 (by decide)).trans arr.unit) ((f.reg 10 (by decide)).trans th) y x
    have g := Frame.scratch put {11,12,13,14} (by decide)
    have bump := exec_wordAdd (dst := 15)
      ((g.reg 15 (by decide)).trans ((f.reg 15 (by decide)).trans ptr))
      ((g.reg 1 (by decide)).trans ((f.reg 1 (by decide)).trans arr.one))
      (show j+1 < 2^w by omega)
    have step : ExecWithin w scanStep a (v.set 15 (.inl (j+1))) 14 :=
      get.within.seq (put.seq bump.within)
    have keep := Frame.scratch step {11,12,13,14,15,16,17} (by decide)
    refine ⟨_,step,arr.keep keep (by decide),(keep.reg 10 (by decide)).trans th,rfl,?_⟩
    rw [add k m X i l]
    exact hv.keep (Frame.set ..) (by decide)
  obtain ⟨d,loop,_,_,_,out⟩ := scan 15 2 (show n < 2^w by omega) I
    (fun _ _ i => ⟨i.2.2.1,i.1.len⟩) base iter
  exact ⟨_,run.within.seq loop,out⟩

end SC.Compressed

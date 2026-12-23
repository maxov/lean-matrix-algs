module
public import Computation.Random.Online.Pack
public import Computation.Random.Online.Buffer
public import Computation.RAM.Prefix

/-! Fill a resident array with independent uniform words from one-bit
queries. The inner loop packs one word at a time in registers. -/
@[expose] public section
namespace RAMLib.Online.WordTable
open Cslib GenericRAM.Algebraic RAMLib.Algebraic Flat Random
noncomputable section
variable {r b w n pc H T p : ℕ} {a : Fin 9 ↪ Fin r} {x z u : Data r}
    {program : Program r} {v : Score (Exit r)}

def slots (a : Fin 9 ↪ Fin r) := (Registers.initial (by decide : 6 ≤ 9)).trans a

def body (a : Fin 9 ↪ Fin r) : Block r :=
  .seq (Pack.sample a) (.cpu (Buffer.save (slots a)))

def fill (a : Fin 9 ↪ Fin r) : Block r := .loop (belowLength (a 0) (a 1)) (body a)

structure Input (w : ℕ) (a : Fin 9 ↪ Fin r) (p n b : ℕ) (x : Data r) : Prop where
  room : p+n < 2^w
  fit : 2^b < 2^w
  idx : x.regs (a 0) = .inl 0
  len : x.regs (a 1) = .inl n
  base : x.regs (a 2) = .inl p
  one : x.regs (a 3) = .inl 1
  bits : x.regs (a 8) = .inl b

structure Prefix (a : Fin 9 ↪ Fin r) (p : ℕ) (x : Data r)
    (i : ℕ) (t : Words.Buffer n b) (z : Data r) : Prop where
  le : i ≤ n
  idx : z.regs (a 0) = .inl i
  reg : ∀ j, j ≠ a 0 → j ≠ a 4 → j ≠ a 5 → j ≠ a 6 → j ≠ a 7 → z.regs j = x.regs j
  cells : ∀ j : Fin n, j.val < i → z.mem (p+j.val) = .inl (t j).val
  frame : ∀ j, j < p ∨ p+i ≤ j → z.mem j = x.mem j

theorem save (h : Input w a p n b x) (i : Fin n) (t : Words.Buffer n b)
    (hz : Prefix a p x i.val t z) (d : Fin (2^b)) (fr : Pack.Fixed a z u)
    (value : u.regs (a 4) = .inl d.val) :
    ∃ y, GenericRAM.ExecWithin w (Buffer.save (slots a)) u y 3 ∧
      Prefix a p x (i.val+1) (Function.update t i d) y := by
  let src : Source := ⟨.word,w,b,h.fit⟩
  let seed : Data r := ⟨Function.update u.regs (a 0) (.inl 0),x.mem⟩
  have keep (j) (h0 : j ≠ a 0) (h4 : j ≠ a 4) (h5 : j ≠ a 5) (h6 : j ≠ a 6)
      (h7 : j ≠ a 7) : seed.regs j = x.regs j :=
    (Function.update_of_ne h0 _ _).trans ((fr.reg j h4 h5 h6 h7).trans (hz.reg j h0 h4 h5 h6 h7))
  have input : Buffer.Input src (slots a) p n seed := by
    refine ⟨h.room,?_,(keep (a 1) ?_ ?_ ?_ ?_ ?_).trans h.len,
      (keep (a 2) ?_ ?_ ?_ ?_ ?_).trans h.base,(keep (a 3) ?_ ?_ ?_ ?_ ?_).trans h.one⟩
    · exact Function.update_self ..
    all_goals simp
  have ready : Buffer.Prefix src (slots a) p seed i.val t u := by
    refine ⟨hz.le,(fr.reg (a 0) (by simp) (by simp) (by simp) (by simp)).trans hz.idx,
      fun j hj _ _ => (Function.update_of_ne hj _ _).symm,?_,?_⟩
    · intro j hj
      rw [fr.mem]
      exact hz.cells j hj
    · intro j hj
      rw [fr.mem]
      exact hz.frame j hj
  obtain ⟨y,go,endAt⟩ := Buffer.save_spec input i t ready d
  have eq : u.set (slots a 4) (.inl d.val) = u := by
    change u.set (a 4) (.inl d.val) = _
    rw [← value]
    simp [GenericRAM.Data.set]
  rw [eq] at go
  exact ⟨y,go,endAt.le,endAt.idx,fun j j0 j4 j5 j6 j7 =>
    (endAt.reg j j0 j4 j5).trans (keep j j0 j4 j5 j6 j7),endAt.cells,endAt.frame⟩

def time (src : Source) (n b : ℕ) := loopTime (Pack.time src b+3) n

/-- Compare online generation with the standalone fair-bit source,
including initialization of the caller's five argument registers. -/
theorem time_le (wide : 2^1 < 2^w) (n b : ℕ) :
    5+time (Source.coin w wide) n b ≤ 3*Words.time .bit n b := by
  change 5+((3+((9+4+3)*b+2)+3+2)*n+2) ≤ 3*((6*b+4+5)*n+3)
  ring_nf
  omega

theorem fill_spec {wide : 2^1 < 2^w} (h : Input w a p n b x)
    (place : Placed (Source.coin w wide) program pc (fill a))
    (f : Words.Buffer n b → ℝ) (done : ∀ t z, Prefix a p x n t z →
      Bound (step (Source.coin w wide) program) v (pc+(fill a).size,z) H T (f t)) :
    Bound (step (Source.coin w wide) program) v (pc,x) H (time (Source.coin w wide) n b+T)
      (v.pay (time (Source.coin w wide) n b) (b*n) + mean f) := by
  refine Bound.uniformLoop (q := b) (k := Pack.time (Source.coin w wide) b+3) place
    (Prefix a p x) (fun _ => 0)
    ⟨Nat.zero_le _,h.idx,fun _ _ _ _ _ _ => rfl,fun _ no => (Nat.not_lt_zero _ no).elim,
      fun _ _ => rfl⟩ ?_ ?_ f done
  · intro i t z hz
    have room := h.room
    have le := hz.le
    exact wordLt_eval (by omega : i < 2^w) (by omega : n < 2^w) hz.idx
      ((hz.reg (a 1) (by simp) (by simp) (by simp) (by simp) (by simp)).trans h.len)
  intro i t z hz U g cont
  have unit := (hz.reg (a 3) (by simp) (by simp) (by simp) (by simp) (by simp)).trans h.one
  have len := (hz.reg (a 8) (by simp) (by simp) (by simp) (by simp) (by simp)).trans h.bits
  have run := Pack.sample_spec (H := H) (v := v) (T := 3+U) place.body.left unit len h.fit
    (fun d => v.pay 3 0 + g d) (by
      intro d u fr val
      obtain ⟨y,go,ok⟩ := save h i t hz d fr val
      apply Bound.cpu place.body.right go
      simpa only [body,Block.size,Nat.add_assoc] using cont d y ok)
  rw [mean_add,mean_const,← Nat.add_assoc,← add_assoc,← Score.pay_add,add_zero] at run
  exact run.mono le_rfl (by omega) le_rfl

def args (a : Fin 9 ↪ Fin r) (p n b : ℕ) : CPU r :=
  .seq (.op (.const (a 0) (.word 0))) <| .seq (.op (.const (a 1) (.word n))) <|
  .seq (.op (.const (a 2) (.word p))) <| .seq (.op (.const (a 3) (.word 1)))
    (.op (.const (a 8) (.word b)))

def generate (a : Fin 9 ↪ Fin r) (p n b : ℕ) : Block r :=
  .seq (.cpu (args a p n b)) (fill a)

structure Written (a : Fin 9 ↪ Fin r) (p : ℕ) (t : Words.Buffer n b) (x z : Data r) : Prop where
  cells : ∀ i, z.mem (p+i.val) = .inl (t i).val
  frame : ∀ j, j < p ∨ p+n ≤ j → z.mem j = x.mem j
  regs : ∀ j, (∀ i, a i ≠ j) → z.regs j = x.regs j

theorem args_spec (wide : 2^1 < 2^w) (room : p+n < 2^w) (fit : 2^b < 2^w) :
    ∃ y, GenericRAM.Exec w (args a p n b) x y 5 ∧ Input w a p n b y ∧
    y.mem = x.mem ∧ ∀ j, (∀ i, a i ≠ j) → y.regs j = x.regs j := by
  refine ⟨_,thenDo 4 (exec_word (Nat.two_pow_pos w)) <|
    thenDo 3 (exec_word (by omega : n < 2^w)) <| thenDo 2 (exec_word (by omega : p < 2^w)) <|
    thenDo 1 (exec_word (by omega : 1 < 2^w)) (exec_word (Nat.lt_two_pow_self.trans fit)),
    ⟨room,fit,?_,?_,?_,?_,?_⟩,rfl,?_⟩
  all_goals try solve | simp [GenericRAM.Data.set]
  intro j hj
  simp [GenericRAM.Data.set,(hj 0).symm,(hj 1).symm,(hj 2).symm,(hj 3).symm,(hj 8).symm]

theorem written_of_prefix {y : Data r}
    {t : Words.Buffer n b} (hz : Prefix a p y n t z)
    (mem : y.mem = x.mem) (regs : ∀ j, (∀ i, a i ≠ j) → y.regs j = x.regs j) :
    Written a p t x z :=
  ⟨fun i => hz.cells i i.isLt,fun j hj => (hz.frame j hj).trans (congrFun mem j),
    fun j hj => (hz.reg j (hj 0).symm (hj 4).symm (hj 5).symm (hj 6).symm
      (hj 7).symm).trans (regs j hj)⟩

theorem generate_spec {wide : 2^1 < 2^w}
    (place : Placed (Source.coin w wide) program pc (generate a p n b))
    (room : p+n < 2^w) (fit : 2^b < 2^w)
    (f : Words.Buffer n b → ℝ) (done : ∀ t z, Written a p t x z →
      Bound (step (Source.coin w wide) program) v (pc+(generate a p n b).size,z) H T (f t)) :
    Bound (step (Source.coin w wide) program) v (pc,x) H (5+time (Source.coin w wide) n b+T)
      (v.pay (5+time (Source.coin w wide) n b) (b*n) + mean f) := by
  obtain ⟨y,go,input,mem,regs⟩ := args_spec (a := a) (x := x) wide room fit
  have run := fill_spec (H := H) (v := v) (T := T) input place.right f (by
    intro t z hz
    simpa only [generate,Block.size,Nat.add_assoc] using done t z (written_of_prefix hz mem regs))
  refine (Bound.cpu place.left go.within run).mono le_rfl (by omega) ?_
  rw [← add_assoc,← Score.pay_add,zero_add]

end
end RAMLib.Online.WordTable

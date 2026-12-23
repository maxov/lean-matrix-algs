module
public import Computation.Algebraic.Width
public import Computation.RAM.Clock

/-!
# Bounding peak space by a successful word width

If a flat run already halts at width w, wider executions follow the
same trace. Every prefix therefore changes at most 2^w memory cells,
even when the actual execution uses much wider words.
-/
public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w v b : ℕ} {s t : State (model K less) r} {p : Program (model K less) r}

private theorem continued_wider (le : w ≤ v) (ok : Outcome.continue w s ≠ .fault) :
    Outcome.continue v s = Outcome.continue w s := by
  have pos : s.pc < 2^w := by simpa [Outcome.continue,model] using ok
  simp [Outcome.continue,model,pos,pos.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) le)]

private theorem primitive {I : Cslib.Program.InstructionSet} {o : I.Op} {x y : I.Data}
    (h : Cslib.Program.Exec I (.op o) x y 1) : I.eval o x = some y := by
  cases h
  assumption

private theorem successful_step (le : w ≤ v) (ok : step w p s ≠ .fault) :
    step v p s = step w p s := by
  have valid : s.pc < 2^w := by
    by_contra bad
    simp [step,model,bad] at ok
  unfold step at ok ⊢
  rw [ite_eq_left (decide_eq_true valid)] at ok ⊢
  rw [ite_eq_left (decide_eq_true (valid.trans_le
    (Nat.pow_le_pow_right (by decide : 0 < 2) le)))]
  cases h : p[s.pc]? with
  | none => rw [h] at ok
  | some instr =>
    rw [h] at ok
    cases instr with
    | op o =>
      cases e : o.eval w s.data with
      | none => simp [e] at ok
      | some x =>
        have ex : Exec w (.op o) s.data x 1 := .op e
        have same : o.eval v s.data = some x := primitive (widen le ex)
        simp only [same,e]
        exact continued_wider le (by simpa [e] using ok)
    | jump => exact continued_wider le ok
    | branch c label =>
      cases e : c.eval w s.data with
      | none => simp [e] at ok
      | some a =>
        have same : c.eval v s.data = some a := by
          cases c
          simp only [Cond.eval,model,Option.ite_none_right_eq_some] at e ⊢
          exact ⟨fun i => wider le (e.1 i),e.2⟩
        simp only [same,e]
        exact continued_wider le (by simpa [e] using ok)
    | halt i =>
      have move : admissible w (s.data.regs i) = true := by simpa [model] using ok
      simp [model,move,wider le move]


private theorem op_safe {x y : Data (model K less) r} {o : Op (model K less) r}
    (h : o.eval w x = some y) (a : ℕ) (high : 2^w ≤ a) : y.mem a = x.mem a := by
  cases o <;> simp only [Op.eval,model,Data.put,Data.move,Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some,Option.some.injEq] at h
  · obtain ⟨_,_,_,rfl⟩ := h; rfl
  · obtain ⟨_,rfl⟩ := h; rfl
  · obtain ⟨_,_,_,rfl⟩ := h; rfl
  · obtain ⟨_,_,_,rfl⟩ := h; rfl
  next ptr src =>
    obtain ⟨j,eq,_,rfl⟩ := h
    have fit : j < 2^w := by
      cases e : x.regs ptr <;> simp [e,address] at eq
      omega
    exact Function.update_of_ne (by omega : a ≠ j) _ _

/-- Every nonterminal algebraic step preserves cells outside the address space. -/
theorem next_safe (h : Next w p s t) (a : ℕ) (high : 2^w ≤ a) :
    t.data.mem a = s.data.mem a := by
  unfold Next step at h
  split at h
  · split at h
    · contradiction
    · next o _ =>
      split at h
      · next x hx =>
        unfold Outcome.continue at h
        split at h
        · cases h; exact op_safe hx a high
        contradiction
      contradiction
    · unfold Outcome.continue at h
      split at h
      · cases h; rfl
      contradiction
    · split at h
      · unfold Outcome.continue at h
        split_ifs at h <;> cases h <;> rfl
      contradiction
    split at h <;> contradiction
  contradiction


private theorem prefix_mem {m j : ℕ} {val : ℕ ⊕ K} {u : State (model K less) r}
    (le : w ≤ v) (small : Runs w p s t m) (stop : step w p t = .halt val)
    (large : Runs v p s u j) (a : ℕ) (high : 2^w ≤ a) : u.data.mem a = s.data.mem a := by
  induction small using Relation.RelatesInSteps.head_induction_on generalizing j with
  | hrefl =>
    cases j with
    | zero => cases large.zero; rfl
    | succ j =>
      obtain ⟨_,first,_⟩ := large.succ'
      unfold Next at first
      rw [successful_step le (by rw [stop]; simp),stop] at first
      contradiction
  | hhead first _ ih =>
    cases j with
    | zero => cases large.zero; rfl
    | succ j =>
      obtain ⟨_,h,tail⟩ := large.succ'
      have same := next_safe first a high
      unfold Next at first h
      rw [successful_step le (by rw [first]; simp),first] at h
      cases h
      exact (ih tail).trans same

/-- A successful width bounds the number of changed cells on every
prefix of every wider run. The clock may extend beyond the halt. -/
theorem peak_of_width {val : ℕ ⊕ K} (le : w ≤ v) (run : Executes w p s val b) (fuel : ℕ) :
    Clock.Space v p fuel s (2^w) := by
  obtain ⟨t,m,path,stop,_⟩ := run
  intro j _ u large
  refine ⟨Finset.range (2^w),by simp,fun i h => (h (Set.mem_univ i)).elim,?_⟩
  intro a ha
  exact prefix_mem le path stop large a (by simpa using ha)

/-- If a machine already succeeds with one bit beyond log₂ N, every
wider run uses at most 2N changed cells. -/
theorem peak_of_log {N : ℕ} {out : List (ℕ ⊕ K)} (pos : 0 < N) (le : N.log2+1 ≤ v)
    (run : ExecutesSlice (N.log2+1) p s out b) (fuel : ℕ) :
    Clock.Space v p fuel s (2*N) := by
  obtain ⟨_,exec⟩ := run.executes
  intro j hj u large
  obtain ⟨W,bound,fr⟩ := peak_of_width le exec fuel _ hj _ large
  rw [pow_succ] at bound
  have := Nat.log2_self_le pos.ne'
  exact ⟨W,by omega,fr⟩

end RAMLib.Algebraic

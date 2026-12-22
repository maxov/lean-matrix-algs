module
public import Algorithms.Machine.Record.Basic
public import Algorithms.Machine.Algebraic.Scan

/-! Scan packed records into a data structure. The invariant sees the
processed records in stack order. Destinations may be scattered anywhere
outside the unread input. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w p b n : ℕ} {s : Data (model K less) r} {ptr one stop : Fin r} {is : List (Fin r)}
    {α : Type*} {enc : α → List (ℕ ⊕ K)} {xs : List α}
    {body : Code (model K less) r} {R : Set (Fin r)} {W : Set ℕ}

theorem keepSlice {V : Type*} {mem other : ℕ → V} {xs : List V} (h : OutputsSlice mem p xs)
    (eq : ∀ j, p ≤ j → j < p+xs.length → other j = mem j) : OutputsSlice other p xs :=
  fun i hi => (eq _ (Nat.le_add_right ..) (Nat.add_lt_add_left hi _)).trans (h i hi)

def collect (ptr one stop : Fin r) (is : List (Fin r)) (body : Code (model K less) r) : Code (model K less) r :=
  .loop (belowLength ptr stop) ((read ptr one is).seq body)

omit [Field K] [DecidableEq K] in
theorem cells_length (enc : α → List (ℕ ⊕ K)) (len : ∀ x, (enc x).length = n) (xs : List α) :
    (xs.flatMap enc).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [len,ih,Nat.succ_mul,Nat.add_comm]

theorem collectDisjoint_spec (I : List α → Data (model K less) r → Prop)
    (len : ∀ x, (enc x).length = is.length) (pos : 0 < is.length)
    (valid : ∀ x, Valid w (enc x)) (distinct : (ptr::one::stop::is).Nodup)
    (allowed : ∀ i ∈ is, i ∈ R) (fixed : ptr ∉ R ∧ one ∉ R ∧ stop ∉ R)
    (outside : ∀ j ∈ W, j < p ∨ p+(xs.reverse.flatMap enc).length ≤ j)
    (stable : ∀ ys u v, I ys u → Frame (M := model K less)
      (insert ptr {i | i ∈ is}) ∅ u v → I ys v)
    (step : ∀ x ys u, x::ys <:+ xs → I ys u → u.regs one = .inl 1 → is.map u.regs = enc x →
      ∃ v, ExecWithin w body u v b ∧ I (x::ys) v ∧ Frame (M := model K less) R W u v)
    (start : I [] s) (atPtr : s.regs ptr = .inl p) (inc : s.regs one = .inl 1)
    (limit : s.regs stop = .inl (p+(xs.reverse.flatMap enc).length))
    (fit : p+(xs.reverse.flatMap enc).length < 2^w)
    (src : OutputsSlice s.mem p (xs.reverse.flatMap enc)) :
    ∃ t, ExecWithin w (collect ptr one stop is body) s t (xs.length*(2*is.length+b+2)+2) ∧
      I xs t ∧ t.regs ptr = .inl (p+(xs.reverse.flatMap enc).length) ∧
      Frame (M := model K less) (insert ptr R) W s t := by
  suffices loop : ∀ zs ys : List α, zs.reverse ++ ys = xs → ∀ q, p ≤ q → ∀ u,
      I ys u → u.regs ptr = .inl q → u.regs one = .inl 1 →
      u.regs stop = .inl (q+(zs.flatMap enc).length) → q+(zs.flatMap enc).length = p+(xs.reverse.flatMap enc).length →
      q+(zs.flatMap enc).length < 2^w →
      OutputsSlice u.mem q (zs.flatMap enc) →
      ∃ t, ExecWithin w (collect ptr one stop is body) u t (zs.length*(2*is.length+b+2)+2) ∧
        I xs t ∧ t.regs ptr = .inl (q+(zs.flatMap enc).length) ∧
        Frame (M := model K less) (insert ptr R) W u t by
    simpa only [List.length_reverse] using
      loop xs.reverse [] (by simp) p le_rfl s start atPtr inc limit rfl fit src
  simp only [List.nodup_cons,List.mem_cons,not_or] at distinct
  intro zs
  induction zs with
  | nil =>
    intro ys eq q _ u ok atU oneU stopU _ room _
    simp only [List.reverse_nil,List.nil_append] at eq
    subst ys
    simp only [List.flatMap_nil,List.length_nil,Nat.add_zero,Nat.zero_mul,Nat.zero_add] at stopU room ⊢
    exact ⟨u,.loop_exit ((wordLt_eval room room atU stopU).trans (by simp)),ok,atU,Frame.refl u⟩
  | cons x zs ih =>
    intro ys eq q lo u ok atU oneU stopU endEq room dataIn
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at eq
    rw [List.flatMap_cons] at dataIn
    simp only [List.flatMap_cons,List.length_append,len,← Nat.add_assoc] at stopU endEq room ⊢
    obtain ⟨head,tail⟩ := unpack dataIn
    rw [len] at tail
    have guard := wordLt_eval (by omega : q < 2^w) room atU stopU
    obtain ⟨m,load,adv,vals,keep,mem⟩ := read_spec is atU oneU (Ne.symm distinct.1.1)
      distinct.1.2.2 distinct.2.1.2 distinct.2.2.2 (by omega : q+is.length < 2^w) (len x)
      head (valid x)
    have fr : Frame (M := model K less) (insert ptr {i | i ∈ is}) ∅ u m :=
      ⟨fun j hj => by simp at hj; exact keep j hj.1 hj.2,fun j _ => congrFun mem j⟩
    have o := (keep one (Ne.symm distinct.1.1) distinct.2.1.2).trans oneU
    have e := (keep stop (Ne.symm distinct.1.2.1) distinct.2.2.1).trans stopU
    obtain ⟨v,run,next,frame⟩ := step x ys m ⟨_,eq⟩ (stable _ _ _ ok fr) o vals
    have unread : OutputsSlice v.mem (q+is.length) (zs.flatMap enc) := by
      intro j hj
      rw [frame.mem _ (fun bad => by have := outside _ bad; omega),mem]
      exact tail j hj
    obtain ⟨t,rest,out,last,done⟩ := ih (x::ys) eq (q+is.length) (by omega) v next
      ((frame.reg ptr fixed.1).trans adv) ((frame.reg one fixed.2.1).trans o)
      ((frame.reg stop fixed.2.2).trans e) endEq room unread
    have iter := Cslib.Program.ExecWithin.loop_iter
      (guard.trans (congrArg some (decide_eq_true (by omega))))
      ((show ExecWithin w (read ptr one is) u m (2*is.length) from ⟨_,le_rfl,load⟩).seq run) rest
    refine ⟨t,iter.mono ?_,out,last,?_,?_⟩
    · rw [List.length_cons,Nat.succ_mul zs.length]; omega
    · intro j hj
      rw [done.reg j hj]
      simp at hj
      rw [frame.reg j hj.2,keep j hj.1 (fun h => hj.2 (allowed _ h))]
    intro j hj
    rw [done.mem j hj,frame.mem j hj,mem]

theorem collect_spec (I : List α → Data (model K less) r → Prop)
    (len : ∀ x, (enc x).length = is.length) (pos : 0 < is.length)
    (valid : ∀ x, Valid w (enc x)) (distinct : (ptr::one::stop::is).Nodup)
    (allowed : ∀ i ∈ is, i ∈ R) (fixed : ptr ∉ R ∧ one ∉ R ∧ stop ∉ R)
    (outside : ∀ j ∈ W, j < p)
    (stable : ∀ ys u v, I ys u → Frame (M := model K less)
      (insert ptr {i | i ∈ is}) ∅ u v → I ys v)
    (step : ∀ x ys u, x::ys <:+ xs → I ys u → u.regs one = .inl 1 → is.map u.regs = enc x →
      ∃ v, ExecWithin w body u v b ∧ I (x::ys) v ∧ Frame (M := model K less) R W u v)
    (start : I [] s) (atPtr : s.regs ptr = .inl p) (inc : s.regs one = .inl 1)
    (limit : s.regs stop = .inl (p+(xs.reverse.flatMap enc).length))
    (fit : p+(xs.reverse.flatMap enc).length < 2^w)
    (src : OutputsSlice s.mem p (xs.reverse.flatMap enc)) :
    ∃ t, ExecWithin w (collect ptr one stop is body) s t (xs.length*(2*is.length+b+2)+2) ∧
      I xs t ∧ t.regs ptr = .inl (p+(xs.reverse.flatMap enc).length) ∧
      Frame (M := model K less) (insert ptr R) W s t :=
  collectDisjoint_spec I len pos valid distinct allowed fixed (fun j hj => .inl (outside j hj))
    stable step start atPtr inc limit fit src

end RAMLib.Algebraic.Record

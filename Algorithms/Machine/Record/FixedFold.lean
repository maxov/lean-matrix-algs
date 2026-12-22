module
public import Algorithms.Machine.Record.VariableFold

/-! A fixed-width record fold with exact cost. The loop manages the
cursor, preserves the input and carries an arbitrary accumulator. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w p q b : ℕ} {s : Data (model K less) r} {ptr one stop : Fin r} {is : List (Fin r)}
    {α β : Type*} {enc : α → List (ℕ ⊕ K)} {xs : List α} {init : β}
    {body : Code (model K less) r} {R : Set (Fin r)} {W : Set ℕ}

theorem sum_fixed (xs : List α) (b : ℕ) :
    (xs.map (fun _ => b)).sum = xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem fixed_spec (f : β → α → β) (I : β → Data (model K less) r → Prop)
    (len : ∀ x, (enc x).length = is.length) (pos : 0 < is.length)
    (valid : ∀ x, Valid w (enc x)) (distinct : (ptr::one::stop::is).Nodup)
    (allowed : ∀ i ∈ is, i ∈ R) (fixed : ptr ∉ R ∧ one ∉ R ∧ stop ∉ R)
    (outside : ∀ j ∈ W, j < p)
    (stable : ∀ a u v, I a u → Frame (M := model K less)
      (insert ptr {i | i ∈ is}) ∅ u v → I a v)
    (step : ∀ x a u, I a u → u.regs one = .inl 1 → is.map u.regs = enc x →
      ∃ v, Exec w body u v b ∧ I (f a x) v ∧ Frame (M := model K less) R W u v)
    (start : I init s) (atPtr : s.regs ptr = .inl p) (inc : s.regs one = .inl 1)
    (limit : s.regs stop = .inl q) (fit : q < 2^w) (last : p+(xs.flatMap enc).length = q)
    (src : OutputsSlice s.mem p (xs.flatMap enc)) :
    ∃ t, Exec w (collect ptr one stop is body) s t (xs.length*(2*is.length+b+2)+2) ∧
      I (xs.foldl f init) t ∧ t.regs ptr = .inl q ∧
      Frame (M := model K less) (insert ptr R) W s t := by
  let J (i : ℕ) (a : β) (u : Data (model K less) r) :=
    I a u ∧ u.regs ptr = .inl i ∧ u.regs one = .inl 1 ∧ u.regs stop = .inl q ∧
      p ≤ i ∧ Frame (M := model K less) (insert ptr R) W s u
  simp only [List.nodup_cons,List.mem_cons,not_or] at distinct
  obtain ⟨t,run,ok,done,_,_,_,fr⟩ := fold_spec (ptr := ptr) (stop := stop)
    (body := (read ptr one is).seq body) f (fun _ => 2*is.length+b) J
    (fun x => (len x).symm ▸ pos) (fun _ _ _ h => ⟨h.2.1,h.2.2.2.1⟩) (by
      rintro x i a u ⟨ok,cur,o,e,lo,prev⟩ inp room
      have head := (unpack (args := enc x) (tail := []) (s := u) (by simpa using inp :
        OutputsSlice u.mem i (enc x ++ []))).1
      rw [len] at room ⊢
      obtain ⟨m,load,adv,vals,keep,mem⟩ := read_spec is cur o (Ne.symm distinct.1.1)
        distinct.1.2.2 distinct.2.1.2 distinct.2.2.2 (by omega : i+is.length < 2^w) (len x)
        head (valid x)
      have first : Frame (M := model K less) (insert ptr {j | j ∈ is}) ∅ u m :=
        ⟨fun j hj => by simp at hj; exact keep j hj.1 hj.2,fun j _ => congrFun mem j⟩
      have o' := (keep one (Ne.symm distinct.1.1) distinct.2.1.2).trans o
      have e' := (keep stop (Ne.symm distinct.1.2.1) distinct.2.2.1).trans e
      obtain ⟨v,run,next,h⟩ := step x a m (stable a _ _ ok first) o' vals
      refine ⟨v,load.seq run,⟨next,(h.reg ptr fixed.1).trans adv,
        (h.reg one fixed.2.1).trans o',(h.reg stop fixed.2.2).trans e',by omega,
        prev.trans ((first.union h).mono ?_ (by simp))⟩,?_⟩
      · intro j hj
        simp at hj ⊢
        grind
      intro j low _
      rw [h.mem j (fun bad => by have := outside j bad; omega),mem])
    fit last ⟨start,atPtr,inc,limit,le_rfl,Frame.refl _⟩ src
  rw [sum_fixed] at run
  exact ⟨_,run,ok,done,fr⟩

end RAMLib.Algebraic.Record

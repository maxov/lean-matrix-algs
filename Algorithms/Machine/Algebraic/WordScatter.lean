module
public import Algorithms.Machine.Record.Fold
public import Algorithms.Machine.Algebraic.Array

/-! Write an indexed word column from two-cell records. The destination
can start uninitialized. Only listed keys are touched. Repeated keys
are allowed when the records agree on their value. -/
@[expose] public section
namespace RAMLib.Algebraic.WordScatter
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w p q : ℕ} {s : Data (model K less) r}
    {ptr one stop base index src tmp : Fin r}
    {α : Type*} {loc val : α → ℕ} {xs : List α}

def pair (K : Type*) (loc val : α → ℕ) (x : α) : List (ℕ ⊕ K) :=
  [.inl (loc x),.inl (val x)]

def scatter (ptr one stop base index src tmp : Fin r) : Code (model K less) r :=
  Record.collect ptr one stop [index,src] (storeAt src tmp base index)

def targets (q : ℕ) (loc : α → ℕ) (xs : List α) : Set ℕ :=
  {j | ∃ x ∈ xs, q+loc x = j}

theorem scatter_spec (inj : Function.Injective loc) (sep : ∀ x, q+loc x < p)
    (small : ∀ x, val x < 2^w) (dest : s.regs base = .inl q)
    (start : s.regs ptr = .inl p) (unit : s.regs one = .inl 1)
    (limit : s.regs stop = .inl (p+xs.length*2)) (room : p+xs.length*2 < 2^w)
    (input : OutputsSlice s.mem p (xs.flatMap (pair K loc val)))
    (free : [ptr,one,stop,base,index,src,tmp].Nodup) :
    ∃ t, ExecWithin w (scatter ptr one stop base index src tmp) s t (xs.length*8+2) ∧
      (∀ x ∈ xs, t.mem (q+loc x) = .inl (val x)) ∧ t.regs ptr = .inl (p+xs.length*2) ∧
      Frame (M := model K less) (insert ptr {index,src,tmp}) (targets q loc xs) s t := by
  let I := fun (ys : List α) (u : Data (model K less) r) =>
    u.regs base = .inl q ∧ ∀ x ∈ ys, u.mem (q+loc x) = .inl (val x)
  have valid : ∀ x, Record.Valid w (pair K loc val x) := by
    intro x
    have := sep x
    have := small x
    simp [Record.Valid,pair,admissible]
    omega
  have len : (xs.reverse.reverse.flatMap (pair K loc val)).length = xs.length*2 := by
    rw [List.reverse_reverse,Record.cells_length (n := 2) _ (fun _ => rfl)]
  simp only [List.nodup_cons,List.mem_cons,not_or] at free
  obtain ⟨t,run,out,last,fr⟩ := Record.collect_spec (ptr := ptr) (one := one) (stop := stop)
    (xs := xs.reverse) (enc := pair K loc val)
    (R := {index,src,tmp}) (W := targets q loc xs) (body := storeAt src tmp base index)
    (b := 2) (is := [index,src]) I (fun _ => rfl) (by simp) valid (by simp; grind only)
    (by simp) (by simp; grind only) (by rintro _ ⟨i,_,rfl⟩; exact sep i)
    (by
      rintro ys u v ⟨addr,ok⟩ h
      exact ⟨(h.reg base (by simp; grind only)).trans addr,fun i hi =>
        (congrFun h.mem_eq _).trans (ok i hi)⟩)
    (by
      rintro i ys u suf ⟨addr,ok⟩ _ vals
      simp only [List.map_cons,List.map_nil,pair,List.cons.injEq] at vals
      have fit := (sep i).trans (by omega : p < 2^w)
      have wr := exec_storeWordAt (w := w) (tmp := tmp) addr vals.1 fit
        (by grind) vals.2.1 (small i)
      have mem : i ∈ xs := List.mem_reverse.mp (suf.subset List.mem_cons_self)
      refine ⟨_,wr.within,⟨Function.update_of_ne (by grind) _ _ |>.trans addr,?_⟩,?_,?_⟩
      · intro j hj
        by_cases eq : j = i
        · subst j; exact Function.update_self ..
        have ne : q+loc j ≠ q+loc i := fun e => eq (inj (Nat.add_left_cancel e))
        exact (Function.update_of_ne ne _ _).trans (ok j ((List.mem_cons.mp hj).resolve_left eq))
      · intro j hj; exact Function.update_of_ne (by simp at hj; tauto) _ _
      intro j hj
      exact Function.update_of_ne (fun e => hj ⟨i,mem,e.symm⟩) _ _)
    ⟨dest,by simp⟩ start unit (by rw [len]; exact limit) (by rw [len]; exact room)
    (by rw [List.reverse_reverse]; exact input)
  rw [len] at last
  rw [List.length_reverse] at run
  exact ⟨t,run,fun i hi => out.2 _ (List.mem_reverse.mpr hi),last,fr⟩

end RAMLib.Algebraic.WordScatter

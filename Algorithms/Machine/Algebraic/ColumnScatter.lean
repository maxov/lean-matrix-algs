module
public import Algorithms.Machine.Record.Fold
public import Algorithms.Machine.Traversal.Stack
public import Algorithms.Machine.Sequence.Overlay

/-! Scatter a sparse field column and retain the keys as a stack for subsequent processing. -/
@[expose] public section
namespace RAMLib.Algebraic.Column
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w b p h : ℕ} {s t : Data (model K less) r} {base index src tmp top one ptr stop : Fin r}
    {α : Type*} {loc : α → ℕ} {data start : α → K} {xs : List α} {x : α} {d : K}

def pair (loc : α → ℕ) (data : α → K) (x : α) : List (ℕ ⊕ K) :=
  [.inl (loc x),.inr (data x)]

def scatterOne (base index src tmp top one : Fin r) : Code (model K less) r :=
  .seq (storeAt src tmp base index) (Record.emit top one [index])

def scatter (ptr one stop base index src tmp top : Fin r) : Code (model K less) r :=
  Record.collect ptr one stop [index,src] (scatterOne base index src tmp top one)

variable [DecidableEq α]

theorem scatterOne_spec (col : Column s (fun i => b+loc i) Sum.inr data)
    (stack : Stack.Holds (fun x => .inl (loc x)) s top h xs)
    (inj : Function.Injective loc) (apart : ∀ i, b+loc i < h) (fit : h+xs.length+1 < 2^w)
    (hb : s.regs base = .inl b) (hi : s.regs index = .inl (loc x))
    (value : s.regs src = .inr d) (inc : s.regs one = .inl 1)
    (free : [tmp,top,one,index,src].Nodup) :
    ∃ t, Exec w (scatterOne base index src tmp top one) s t 4 ∧
      Column t (fun i => b+loc i) Sum.inr (Function.update data x d) ∧
      Stack.Holds (fun x => .inl (loc x)) t top h (x::xs) ∧
      Frame (M := model K less) {tmp,top} {b+loc x,h+xs.length} s t := by
  have low := apart x
  simp only [List.nodup_cons,List.mem_cons,not_or] at free
  have wr := exec_storeFieldAt (tmp := tmp) hb hi (by omega : b+loc x < 2^w) (by omega) value
  let m := (s.set tmp (.inl (b+loc x))).write (b+loc x) (.inr d)
  have fr : Frame (M := model K less) {tmp} {b+loc x} s m := by
    refine ⟨fun j ne => ?_,fun j ne => ?_⟩
    · exact Function.update_of_ne ne _ _
    exact Function.update_of_ne ne _ _
  have stay := stack.keep (t := m) (fr.reg _ (by simp; omega))
    (fun j lo _ => fr.mem j (by simp; omega))
  obtain ⟨t,e,out,last⟩ := stay.push (x := x) (i := index)
    ((fr.reg _ (by simp; omega)).trans inc) (by omega) (by omega)
    ((fr.reg _ (by simp; omega)).trans hi) fit (decide_eq_true (by omega : loc x < 2^w))
  have inject : Function.Injective (fun i => b+loc i) := fun _ _ eq => inj (Nat.add_left_cancel eq)
  refine ⟨t,wr.seq e,?_,out,(fr.union last).mono (by intro i hi; simp at hi ⊢; exact hi.symm) (by intro i hi; simp at hi ⊢; exact hi.symm)⟩
  have mid : Column m (fun i => b+loc i) Sum.inr (Function.update data x d) :=
    col.update inject (by simp [m,Data.write]) (fun j ne => fr.mem j ne)
  exact mid.frame last (fun i => by have := apart i; simp; omega)


theorem scatter_spec (col : Column s (fun i => b+loc i) Sum.inr start)
    (inj : Function.Injective loc) (apart : ∀ i, b+loc i < h) (room : h+xs.length ≤ p)
    (hb : s.regs base = .inl b) (empty : s.regs top = .inl h)
    (inc : s.regs one = .inl 1) (atPtr : s.regs ptr = .inl p)
    (limit : s.regs stop = .inl (p+(xs.reverse.flatMap (pair loc data)).length))
    (fit : p+(xs.reverse.flatMap (pair loc data)).length < 2^w)
    (input : OutputsSlice s.mem p (xs.reverse.flatMap (pair loc data)))
    (free : [ptr,one,stop,base,index,src,tmp,top].Nodup) :
    ∃ t, ExecWithin w (scatter ptr one stop base index src tmp top) s t (xs.length*10+2) ∧
      Column t (fun i => b+loc i) Sum.inr (overlay start data xs) ∧
      Stack.Holds (fun x => .inl (loc x)) t top h xs ∧
      t.regs ptr = .inl (p+(xs.reverse.flatMap (pair loc data)).length) ∧
      Frame (M := model K less) {ptr,index,src,tmp,top}
        (Set.range (fun i => b+loc i) ∪ Set.Ico h (h+xs.length)) s t := by
  let I (ys : List α) (u : Data (model K less) r) :=
    Column u (fun i => b+loc i) Sum.inr (overlay start data ys) ∧
      Stack.Holds (fun x => .inl (loc x)) u top h ys ∧ u.regs base = .inl b
  have valid (x : α) : Record.Valid w (pair loc data x) := by
    have := apart x
    simp [Record.Valid,pair,admissible]
    omega
  simp only [List.nodup_cons,List.mem_cons,not_or] at free
  obtain ⟨t,e,done,last,fr⟩ := Record.collect_spec (xs := xs)
    (R := {index,src,tmp,top}) (W := Set.range (fun i => b+loc i) ∪ Set.Ico h (h+xs.length))
    (body := scatterOne base index src tmp top one) (b := 4) (is := [index,src])
    I (fun _ => rfl) (by simp) valid (by simp; grind only) (by simp) (by simp; grind only)
    (by
      rintro j (⟨i,rfl⟩|⟨_,lt⟩)
      · exact (apart i).trans_le ((Nat.le_add_right ..).trans room)
      clear free; omega)
    (by
      rintro ys u v ⟨col,st,ba⟩ fr
      exact ⟨col.keep (fun _ => congrFun fr.mem_eq _),
        st.keep (fr.reg _ (by simp; grind only)) (fun _ _ _ => congrFun fr.mem_eq _),
        (fr.reg _ (by simp; grind only)).trans ba⟩)
    (by
      rintro i ys u suf ⟨col,st,ba⟩ oneU vals
      have len := suf.length_le
      rw [List.length_cons] at len
      simp only [List.map_cons,List.map_nil,pair,List.cons.injEq] at vals
      obtain ⟨v,e,c,q,fr⟩ := scatterOne_spec (w := w) (x := i) (tmp := tmp)
        col st inj apart (by clear free; omega) ba vals.1 vals.2.1 oneU (by simp; grind only)
      refine ⟨v,e.within,⟨c,q,(fr.reg base (by simp; grind only)).trans ba⟩,fr.mono ?_ ?_⟩
      · intro j hj; simp at hj ⊢; rcases hj with rfl|rfl <;> simp
      intro j hj
      rcases hj with rfl|hj
      · exact .inl ⟨i,rfl⟩
      have eq : j = h+ys.length := hj
      rw [eq]
      exact .inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left len _⟩)
    ⟨col,⟨empty,trivial⟩,hb⟩ atPtr inc limit fit input
  exact ⟨t,e,done.1,done.2.1,last,fr⟩

end RAMLib.Algebraic.Column

import Algorithms.Matrix.Indexed.SparseCopy

/-! Scatter from parallel arrays of keys and values. The conversion
block may translate between field and word cells. Only the indexed
destination cells change, even when the table is much larger. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.SparseCopy
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {V : Type} {n p j w a b : ℕ} {s t : D} {e : V ≃ Fin n}
    {xs : List V} {f g : V → ℕ ⊕ ℝ} {op : Block}

def fromValues (op : Block) : Block :=
  writeFrom (.seq (.op (.load 23 6)) (.seq (.op (.alu .wordAdd 6 ![6,1])) op))

def spare : Set Reg := {3,4,6,21,23}

theorem fromValuesAt_spec
    (convert : ∀ x ∈ xs, ∀ d : D, (∀ i ∉ spare, d.regs i = s.regs i) →
      (∀ i, p+n ≤ i → d.mem i = s.mem i) → d.regs 4 = .inl (e x).val → d.regs 23 = f x →
      ∃ u, ExecWithin w op d u b ∧ u.regs 23 = g x ∧ Frame (M := real) {21,23} ∅ d u)
    (valid : ∀ x ∈ xs, admissible w (f x) = true ∧ admissible w (g x) = true)
    (base : s.regs 5 = .inl p) (one : s.regs 1 = .inl 1)
    (start : s.regs 3 = .inl j) (stop : s.regs 7 = .inl (j+xs.length))
    (fromPtr : s.regs 6 = .inl a)
    (gap : p+n ≤ j ∨ j+xs.length ≤ p) (room : j+xs.length < 2^w)
    (sep : p+n ≤ a) (fit : a+xs.length < 2^w)
    (src : OutputsSlice s.mem j (Stable.keys e xs)) (vals : OutputsSlice s.mem a (xs.map f)) :
    ∃ t, ExecWithin w (fromValues op) s t (xs.length*(b+8)+2) ∧
      (∀ x ∈ xs, t.mem (p+(e x).val) = g x) ∧
      Frame (M := real) spare (targets e p xs) s t := by
  let I (ys : List V) (d : D) :=
    (∀ i ∉ spare, d.regs i = s.regs i) ∧ (∀ i, p+n ≤ i → d.mem i = s.mem i) ∧
    d.regs 6 = .inl (a+ys.length) ∧
    ∀ zs, xs = ys.reverse ++ zs → OutputsSlice d.mem (a+ys.length) (zs.map f)
  obtain ⟨u,go,out,_,fr⟩ := writeFrom_spec (w := w) (R := {6,21,23}) (b := 2+b)
    (read := .seq (.op (.load 23 6)) (.seq (.op (.alu .wordAdd 6 ![6,1])) op))
    (f := g) I (by
      refine ⟨fun _ _ => rfl,fun _ _ => rfl,fromPtr,?_⟩
      intro zs eq
      simp at eq
      subst zs
      exact vals) (by decide) (by
      rintro ys d u ⟨k,mem,ptr,data⟩ reg same
      refine ⟨fun i hi => (reg i (by simp [spare] at hi; simp [hi])).trans (k i hi),
        fun i hi => (same i hi).trans (mem i hi),(reg 6 (by decide)).trans ptr,?_⟩
      intro zs eq
      exact Algebraic.Record.keepSlice (data zs eq) fun i hi _ => same _ (by omega)) (by
      rintro x ys d ⟨zs,eq⟩ ⟨k,mem,ptr,data⟩ unit idx
      have list : xs = ys.reverse ++ x :: zs.reverse := by
        simpa using congrArg List.reverse eq.symm
      have len : xs.length = ys.length+(zs.length+1) := by
        simpa using congrArg List.length list
      have hx : x ∈ xs := by rw [list]; simp
      obtain ⟨first,tail⟩ := outputsSlice_cons.mp (data _ list)
      have load := exec_read (dst := 23) ptr first (by omega : a+ys.length < 2^w) (valid x hx).1
      let v := d.set 23 (f x)
      have inc := exec_wordAdd (x := v) (a := 6) (b := 1) (dst := 6) (u := a+ys.length)
        (v := 1) ptr unit (by omega : a+ys.length+1 < 2^w)
      let m := v.set 6 (.inl (a+ys.length+1))
      have live (i) (hi : i ∉ spare) : m.regs i = s.regs i := by
        simp [spare] at hi
        simp [m,v,Data.set,hi,k i (by simp [spare,hi])]
      obtain ⟨t,run,val,safe⟩ := convert x hx m live mem idx rfl
      refine ⟨t,(load.within.seq (inc.within.seq run)).mono (by omega),val,
        ⟨fun i hi => (safe.reg i (by simp [spare] at hi; simp [hi])).trans (live i hi),
          fun i hi => (congrFun safe.mem_eq i).trans (mem i hi),?_,?_⟩,?_,?_⟩
      · rw [List.length_cons,← Nat.add_assoc]
        exact safe.reg 6 (by decide)
      · intro more hm
        rw [List.reverse_cons,List.append_assoc,List.singleton_append] at hm
        have same := (List.cons.inj (List.append_cancel_left (list.symm.trans hm))).2
        rw [← same,List.length_cons,← Nat.add_assoc,safe.mem_eq]
        exact tail
      · intro i hi
        simp at hi
        rw [safe.reg i (by simp [hi])]
        simp [m,v,Data.set,hi]
      exact fun i _ => congrFun safe.mem_eq i)
    (fun x hx => (valid x hx).2) base one start stop gap (by omega) room src
  rw [show 2+b+6 = b+8 by omega] at go
  exact ⟨u,go,out,fr.mono (by intro i; simp [spare]) le_rfl⟩

theorem fromValues_spec
    (convert : ∀ x ∈ xs, ∀ d : D, (∀ i ∉ spare, d.regs i = s.regs i) → d.regs 23 = f x →
      ∃ u, ExecWithin w op d u b ∧ u.regs 23 = g x ∧ Frame (M := real) {21,23} ∅ d u)
    (valid : ∀ x ∈ xs, admissible w (f x) = true ∧ admissible w (g x) = true)
    (base : s.regs 5 = .inl p) (one : s.regs 1 = .inl 1)
    (start : s.regs 3 = .inl j) (stop : s.regs 7 = .inl (j+xs.length))
    (fromPtr : s.regs 6 = .inl a)
    (gap : p+n ≤ j ∨ j+xs.length ≤ p) (room : j+xs.length < 2^w)
    (sep : p+n ≤ a) (fit : a+xs.length < 2^w)
    (src : OutputsSlice s.mem j (Stable.keys e xs)) (vals : OutputsSlice s.mem a (xs.map f)) :
    ∃ t, ExecWithin w (fromValues op) s t (xs.length*(b+8)+2) ∧
      (∀ x ∈ xs, t.mem (p+(e x).val) = g x) ∧
      Frame (M := real) spare (targets e p xs) s t :=
  fromValuesAt_spec (fun x hx d keep _ _ => convert x hx d keep)
    valid base one start stop fromPtr gap room sep fit src vals

theorem fields_spec {val : V → ℝ} (base : s.regs 5 = .inl p) (one : s.regs 1 = .inl 1)
    (start : s.regs 3 = .inl j) (stop : s.regs 7 = .inl (j+xs.length))
    (fromPtr : s.regs 6 = .inl a)
    (gap : p+n ≤ j ∨ j+xs.length ≤ p) (room : j+xs.length < 2^w)
    (sep : p+n ≤ a) (fit : a+xs.length < 2^w)
    (src : OutputsSlice s.mem j (Stable.keys e xs))
    (vals : OutputsSlice s.mem a (xs.map (fun x => .inr (val x)))) :
    ∃ t, ExecWithin w (fromValues .skip) s t (xs.length*8+2) ∧
      (∀ x ∈ xs, t.mem (p+(e x).val) = .inr (val x)) ∧
      Frame (M := real) spare (targets e p xs) s t :=
  fromValues_spec (b := 0) (f := fun x => .inr (val x)) (g := fun x => .inr (val x))
    (fun _ _ d _ value => ⟨d,⟨0,le_rfl,.skip⟩,value,Frame.refl d⟩)
    (fun _ _ => ⟨rfl,rfl⟩) base one start stop fromPtr gap room sep fit src vals

end MatrixAlgorithms.Indexed.SparseCopy

import Algorithms.Matrix.Indexed.Stable
import Algorithms.Machine.Algebraic.WordScatter

/-! Copy or reset an indexed subarray, charging only the keys in the
stream. The source and destination columns need not be adjacent. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.SparseCopy
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {V : Type} {n p j w : ℕ} {s t : D} {e : V ≃ Fin n} {value : V → ℕ}
    {xs : List V} {load : Bool}

def targets (e : V ≃ Fin n) (p : ℕ) (xs : List V) :=
  WordScatter.targets p (fun v => (e v).val) xs

def source (load : Bool) : Block := if load then loadAt 23 21 6 4 else .op (.copy 23 22)

/-- Scatter values read or computed in key order. The input state
tracks the keys processed so far, most recent first. -/
def writeFrom (read : Block) : Block :=
  Record.collect 3 1 7 [4] (.seq read (storeAt 23 21 5 4))

def write (load : Bool) := writeFrom (source load)

def Provided (load : Bool) (e : V ≃ Fin n) (p w : ℕ) (value : V → ℕ) (s : D) :=
  if load then ∃ a, s.regs 6 = .inl a ∧ p+n ≤ a ∧ a+n ≤ 2^w ∧
    ∀ v, s.mem (a+(e v).val) = .inl (value v)
  else ∀ v, s.regs 22 = .inl (value v)

theorem Provided.keep (h : Provided load e p w value s)
    (a : t.regs 6 = s.regs 6) (b : t.regs 22 = s.regs 22)
    (mem : ∀ i, p+n ≤ i → t.mem i = s.mem i) : Provided load e p w value t := by
  unfold Provided at *
  by_cases mode : load = true <;> simp only [mode, ↓reduceIte] at h ⊢
  · obtain ⟨i,base,lo,hi,data⟩ := h
    exact ⟨i,a.trans base,lo,hi,fun v => (mem _ (by omega)).trans (data v)⟩
  exact fun v => b.trans (h v)

theorem Provided.get (h : Provided load e p w value s) {v : V}
    (idx : s.regs 4 = .inl (e v).val) (fit : value v < 2^w) :
    ∃ t, ExecWithin w (source load) s t 2 ∧ t.regs 23 = .inl (value v) ∧
      Frame (M := real) {21,23} ∅ s t := by
  unfold Provided source at *
  by_cases mode : load = true <;> simp only [mode, ↓reduceIte] at h ⊢
  · obtain ⟨i,base,_,hi,data⟩ := h
    have go := exec_loadWordAt (tmp := 21) (dst := 23) base idx
      (by omega : i+(e v).val < 2^w) fit (data v)
    exact ⟨_,go.within,by simp [Data.set],Frame.scratch go.within _ (by decide)⟩
  have go := exec_copy (dst := 23) (h v) fit
  exact ⟨_,go.within.mono (by decide),by simp [Data.set],Frame.scratch go.within _ (by decide)⟩

theorem writeFrom_spec {read : Block} {b : ℕ} {R : Set Reg} {f : V → ℕ ⊕ ℝ}
    (I : List V → D → Prop) (init : I [] s)
    (fixed : (1 : Reg) ∉ R ∧ (3 : Reg) ∉ R ∧ (4 : Reg) ∉ R ∧ (5 : Reg) ∉ R ∧ (7 : Reg) ∉ R)
    (stable : ∀ ys u v, I ys u →
      (∀ i ∉ ({3,4,21} : Set Reg), v.regs i = u.regs i) →
      (∀ i, p+n ≤ i → v.mem i = u.mem i) → I ys v)
    (step : ∀ x ys d, x::ys <:+ xs.reverse → I ys d → d.regs 1 = .inl 1 →
      d.regs 4 = .inl (e x).val →
      ∃ u, ExecWithin w read d u b ∧ u.regs 23 = f x ∧ I (x::ys) u ∧ Frame R ∅ d u)
    (valid : ∀ x ∈ xs, admissible w (f x) = true)
    (base : s.regs 5 = .inl p) (one : s.regs 1 = .inl 1)
    (start : s.regs 3 = .inl j) (stop : s.regs 7 = .inl (j+xs.length))
    (gap : p+n ≤ j ∨ j+xs.length ≤ p) (cap : p+n ≤ 2^w) (room : j+xs.length < 2^w)
    (src : OutputsSlice s.mem j (Stable.keys e xs)) :
    ∃ t, ExecWithin w (writeFrom read) s t (xs.length*(b+6)+2) ∧
      (∀ x ∈ xs, t.mem (p+(e x).val) = f x) ∧ I xs.reverse t ∧
      Frame (M := real) (insert 3 (insert 4 (insert 21 R))) (targets e p xs) s t := by
  obtain ⟨r1,r3,r4,r5,r7⟩ := fixed
  let P (ys : List V) (d : D) := I ys d ∧ d.regs 5 = .inl p ∧
    ∀ x ∈ ys, d.mem (p+(e x).val) = f x
  have len : (xs.reverse.reverse.flatMap (Stable.cell e)).length = xs.length := by
    rw [List.reverse_reverse]; exact Stable.keys_length e xs
  obtain ⟨t,run,out,_,fr⟩ := Record.collectDisjoint_spec (w := w) (ptr := 3) (one := 1) (stop := 7) (is := [4])
    (xs := xs.reverse) (enc := Stable.cell e) (R := insert 4 (insert 21 R)) (W := targets e p xs)
    (body := .seq read (storeAt 23 21 5 4)) (b := b+2) P
    (fun _ => rfl) (by decide) (by intro x; simp [Record.Valid,Stable.cell,admissible]; omega)
    (by decide) (by simp) (by simp [r1,r3,r7]) (by rintro _ ⟨i,_,rfl⟩; dsimp only; omega)
    (by
      rintro ys d u ⟨live,dst,inv⟩ keep
      exact ⟨stable _ _ _ live (fun i hi => keep.reg i (by simp at hi ⊢; tauto))
        (fun i _ => congrFun keep.mem_eq i),(keep.reg 5 (by decide)).trans dst,
        fun x hx => (congrFun keep.mem_eq _).trans (inv x hx)⟩)
    (by
      rintro x ys d suf ⟨live,dst,inv⟩ oneD fields
      have idx : d.regs 4 = .inl (e x).val := (List.cons.inj fields).1
      obtain ⟨u,get,val,next,k⟩ := step x ys d suf live oneD idx
      have mem : x ∈ xs := List.mem_reverse.mp (suf.subset List.mem_cons_self)
      have wr := exec_storeAt (w := w) (tmp := 21) (src := 23) ((k.reg 5 r5).trans dst)
        ((k.reg 4 r4).trans idx) (by omega : p+(e x).val < 2^w) (by decide)
        (by rw [val]; exact valid x mem)
      rw [val] at wr
      have same (i) (ne : i ≠ p+(e x).val) :
          ((u.set 21 (.inl (p+(e x).val))).write (p+(e x).val) (f x)).mem i = d.mem i :=
        (Function.update_of_ne ne _ _).trans (congrFun k.mem_eq _)
      refine ⟨_,get.seq wr.within,⟨stable _ _ _ next ?_ ?_,
        (k.reg 5 r5).trans dst,?_⟩,?_,?_⟩
      · intro i hi; simp at hi; exact Function.update_of_ne hi.2.2 _ _
      · intro i hi; exact Function.update_of_ne (by omega : i ≠ p+(e x).val) _ _
      · intro y hy
        by_cases eq : y = x
        · subst y; exact Function.update_self ..
        have ne : p+(e y).val ≠ p+(e x).val :=
          fun he => eq (e.injective (Fin.ext (Nat.add_left_cancel he)))
        exact (same _ ne).trans (inv y ((List.mem_cons.mp hy).resolve_left eq))
      · intro i hi
        simp at hi
        exact (Function.update_of_ne hi.2.1 _ _).trans (k.reg i hi.2.2)
      exact fun i hi => same i (fun eq => hi ⟨x,mem,eq.symm⟩))
    ⟨init,base,by simp⟩ start one (by rw [len]; exact stop) (by rw [len]; exact room)
    (by rw [List.reverse_reverse]; exact src)
  rw [List.length_reverse] at run
  exact ⟨t,run.mono (by simp only [List.length_cons,List.length_nil]; ring_nf; omega),
    fun x hx => out.2.2 x (List.mem_reverse.mpr hx),out.1,fr⟩

theorem write_spec (h : Provided load e p w value s) (fit : ∀ v, value v < 2^w)
    (base : s.regs 5 = .inl p) (one : s.regs 1 = .inl 1)
    (start : s.regs 3 = .inl j) (stop : s.regs 7 = .inl (j+xs.length))
    (gap : p+n ≤ j) (room : j+xs.length < 2^w)
    (src : OutputsSlice s.mem j (Stable.keys e xs)) :
    ∃ t, ExecWithin w (write load) s t (xs.length*8+2) ∧
      (∀ x ∈ xs, t.mem (p+(e x).val) = .inl (value x)) ∧
      Frame (M := real) {3,4,21,23} (targets e p xs) s t := by
  obtain ⟨t,go,out,_,fr⟩ := writeFrom_spec (w := w) (read := source load) (b := 2)
    (R := {21,23}) (f := fun v => .inl (value v))
    (fun _ d => Provided load e p w value d) h (by decide)
    (fun _ _ _ live reg mem => live.keep (reg 6 (by decide)) (reg 22 (by decide)) mem)
    (by
      intro x ys d _ live _ idx
      obtain ⟨u,get,val,k⟩ := live.get idx (fit x)
      exact ⟨u,get,val,live.keep (k.reg 6 (by decide)) (k.reg 22 (by decide))
        (fun i _ => congrFun k.mem_eq i),k⟩)
    (fun x _ => decide_eq_true (fit x)) base one start stop (.inl gap) (by omega) room src
  exact ⟨t,go,out,fr.mono (by simp) le_rfl⟩

end MatrixAlgorithms.Indexed.SparseCopy

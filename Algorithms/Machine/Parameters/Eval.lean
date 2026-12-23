module
public import Algorithms.Machine.Parameters.Budget
public import Algorithms.Machine.Algebraic.Arithmetic
public import Algorithms.Machine.Algebraic.Literal
public import Algorithms.Machine.RAM.Prefix

/-! Fixed instruction sequences for parameters stored in registers.
The argument bank starts at `base`. A computation returns its value at
`dst` and can use higher registers as temporaries. Memory and all lower
registers are preserved. In particular the caller can have live data. -/
@[expose] public section
noncomputable section
namespace RAMLib.Parameters
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic Growth

abbrev Cell := ℕ ⊕ ℝ
abbrev State (r : ℕ) := Data real r
abbrev CPU (r : ℕ) := Code real r

structure Context (α : Type) (p : ℕ) where
  size : α → ℕ
  args : α → Fin p → ℕ

variable {α : Type} {p r w base dst d : ℕ} {E : Context α p} {x : α}
    {s t u : State r} {v : α → Cell}

def Loaded (E : Context α p) (x : α) (base : ℕ) (s : State r) :=
  ∀ (i : Fin p) (j : Fin r), j.val = base+i.val → s.regs j = .inl (E.args x i)

structure Keeps (d : ℕ) (s t : State r) : Prop where
  mem : t.mem = s.mem
  reg : ∀ i : Fin r, i.val < d → t.regs i = s.regs i

theorem Keeps.refl (s : State r) (d : ℕ) : Keeps d s s := ⟨rfl,fun _ _ => rfl⟩

theorem Keeps.mono (a : Keeps dst s t) (h : d ≤ dst) : Keeps d s t :=
  ⟨a.mem,fun i hi => a.reg i (hi.trans_le h)⟩

theorem Keeps.trans (a : Keeps d s t) (b : Keeps d t u) : Keeps d s u :=
  ⟨b.mem.trans a.mem,fun i hi => (b.reg i hi).trans (a.reg i hi)⟩

theorem Keeps.set (s : State r) (i : Fin r) (z : Cell) : Keeps i.val s (s.set i z) := by
  refine ⟨rfl,fun j lt => ?_⟩
  simp [Data.set,show j ≠ i by intro h; subst j; omega]

theorem Loaded.keep (a : Loaded E x base s) (h : Keeps d s t) (le : base+p ≤ d) :
    Loaded E x base t :=
  fun i j e => (h.reg j (by omega)).trans (a i j e)

/-- Code selection precedes the input, width and machine state. -/
def Computes (E : Context α p) (v : α → Cell) : Prop :=
  ∃ k : ℕ, ∀ (r base dst : ℕ), base+p ≤ dst → ∀ room : dst+k < r, ∃ c : CPU r,
    ∀ x w, width (E.size x) k ≤ w → ∀ s, Loaded E x base s →
      ∃ t, ExecWithin w c s t (time (E.size x) k) ∧
        t.regs ⟨dst,by omega⟩ = v x ∧ Keeps dst s t

structure Word (E : Context α p) (f : α → ℕ) : Prop where
  poly : Polynomial E.size f
  eval : Computes E (fun x => .inl (f x))

def Field (E : Context α p) (f : α → ℚ) : Prop :=
  Computes E (fun x => .inr (f x : ℝ))

theorem Word.arg (i : Fin p) (h : Polynomial E.size (fun x => E.args x i)) :
    Word E (fun x => E.args x i) := by
  obtain ⟨k,hk⟩ := fits h
  refine ⟨h,k,fun r base dst before room => ?_⟩
  let a : Fin r := ⟨base+i.val,by omega⟩
  let b : Fin r := ⟨dst,by omega⟩
  exact ⟨.op (.copy b a),fun x w wide s input =>
    ⟨_,(exec_copy (input i a rfl) (hk x w wide)).within.mono one_le_time,by simp [b,Data.set],
      Keeps.set s b _⟩⟩

theorem Word.const (c : ℕ) : Word E (fun _ => c) := by
  have h := Polynomial.const (s := E.size) c
  obtain ⟨k,hk⟩ := fits h
  refine ⟨h,k,fun r base dst _ room => ?_⟩
  let b : Fin r := ⟨dst,by omega⟩
  exact ⟨.op (.const b (.word c)),fun x w wide s _ =>
    ⟨_,(exec_word (hk x w wide)).within.mono one_le_time,by simp [b,Data.set],Keeps.set s b _⟩⟩

theorem Field.const (c : ℚ) : Field E (fun _ => c) := by
  refine ⟨0,fun r base dst _ room => ?_⟩
  let b : Fin r := ⟨dst,by omega⟩
  exact ⟨.op (.const b (.rational c)),fun x w _ s _ =>
    ⟨_,(exec_rational w c).within.mono one_le_time,by simp [b,Data.set],Keeps.set s b _⟩⟩

end RAMLib.Parameters

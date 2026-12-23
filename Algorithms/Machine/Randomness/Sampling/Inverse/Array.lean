import Algorithms.Machine.Randomness.Sampling.Inverse.Scalar
import Algorithms.Machine.Algebraic.Tabulate

/-! In-place decoding of a contiguous ticket array. The caller
can keep adjacent batches in memory throughout the scan. -/
noncomputable section
namespace RAMLib.Random.Inverse
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic Formula
variable {w R n p : ℕ} {g : Grid} {s : Data real 38} {e : Expr}

def scan : Tabulate 38 := ⟨33,34,35,32,26,36,by decide,by decide⟩
def bank := Registers.initial (show 32 ≤ 38 by decide)
def element (e : Expr) : Code real 38 :=
  .seq (.seq (loadAt 30 36 32 33) (.op (.copy 22 37))) (Registers.rename bank (scalar e))
def array (e : Expr) := scan.program (element e)
def Grid.arrayTime (g : Grid) (e : Expr) (n : ℕ) := 1+(n*(3+g.time e+3+2)+2)

def saved (i : Fin 38) := i = 1 ∨ i = 24 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 31 ∨
  i = 32 ∨ i = 34 ∨ i = 35 ∨ i = 37

structure Ready (g : Grid) (R p n : ℕ) (s : Data real 38) : Prop
    extends Setup g R (Registers.view bank s) where
  base : s.regs 32 = .inl p
  lenArray : s.regs 34 = .inl n
  one : s.regs 35 = .inl 1
  hi : s.regs 37 = .inl (2^g.bits)

theorem Ready.keep {d : Data real 38} (h : Ready g R p n s)
    (k : ∀ i, saved i → d.regs i = s.regs i) : Ready g R p n d := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · exact (k 1 (by simp [saved])).trans h.terms
  · exact (k 24 (by simp [saved])).trans h.len
  · exact (k 27 (by simp [saved])).trans h.radius
  · exact (k 28 (by simp [saved])).trans h.offset
  · exact (k 29 (by simp [saved])).trans h.mesh
  · exact (k 31 (by simp [saved])).trans h.den
  · exact (k 32 (by simp [saved])).trans h.base
  · exact (k 34 (by simp [saved])).trans h.lenArray
  · exact (k 35 (by simp [saved])).trans h.one
  · exact (k 37 (by simp [saved])).trans h.hi

theorem element_spec (f : g.Fits w) (room : e.depth ≤ 11) (h : Ready g R p n s)
    (wide : R < 2^w) (endFit : p+n ≤ 2^w) (i : Fin n) (j : Fin R)
    (idx : s.regs 33 = .inl i.val) (cell : s.mem (p+i.val) = .inl j.val) :
    ∃ t, Exec w (element e) s t (3+g.time e) ∧ t.regs 26 = .inr (g.value e j) ∧
      t.regs 33 = .inl i.val ∧ (∀ l, saved l → t.regs l = s.regs l) ∧ t.mem = s.mem := by
  let u := ((s.set 36 (.inl (p+i.val))).set 30 (.inl j.val)).set 22 (.inl (2^g.bits))
  have run : Exec w (.seq (loadAt 30 36 32 33) (.op (.copy 22 37))) s u 3 :=
    (exec_loadWordAt h.base idx (by omega) (j.isLt.trans wide) cell).seq
      (exec_copy (n := 2^g.bits) (by exact h.hi) (by have := f.size; omega))
  have start : Setup g R (Registers.view bank u) :=
    ⟨h.terms,h.len,h.radius,h.offset,h.mesh,h.den⟩
  obtain ⟨v,ex,val,a,b⟩ := scalar_spec (j := j) f room start rfl rfl wide
  obtain ⟨t,code,eq,rest⟩ := Registers.invoke (x := u) (by decide : 32 ≤ 38) ex
  have read (l : Fin 32) := congrArg (fun z => z.regs l) eq
  refine ⟨_,run.seq code,(read 26).trans val,(rest 33 (by decide)).trans idx,?_,
    (congrArg Data.mem eq).trans b⟩
  rintro l (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact ((read 1).trans a.terms).trans h.terms.symm
  · exact ((read 24).trans a.len).trans h.len.symm
  · exact ((read 27).trans a.radius).trans h.radius.symm
  · exact ((read 28).trans a.offset).trans h.offset.symm
  · exact ((read 29).trans a.mesh).trans h.mesh.symm
  · exact ((read 31).trans a.den).trans h.den.symm
  · exact rest 32 (by decide)
  · exact rest 34 (by decide)
  · exact rest 35 (by decide)
  · exact rest 37 (by decide)

theorem array_spec (f : g.Fits w) (room : e.depth ≤ 11) (pure : readOnly (element e))
    (h : Ready g R p n s) (wide : R < 2^w) (fit : n < 2^w) (endFit : p+n ≤ 2^w)
    (x : Fin n → Fin R) (cells : ∀ i, s.mem (p+i.val) = .inl (x i).val) :
    ∃ t, Exec w (array e) s t (g.arrayTime e n) ∧
      WritesIn w (array e) s (Set.Ico p (p+n)) ∧
      (∀ i, t.mem (p+i.val) = .inr (g.value e (x i))) ∧
      (∀ l, saved l → t.regs l = s.regs l) ∧
      (∀ a, a < p ∨ p+n ≤ a → t.mem a = s.mem a) := by
  refine scan.spec saved (z := fun i => .inr (g.value e (x i))) ?_ ?_ (fun _ => rfl)
    h.one h.lenArray h.base fit endFit pure ?_
  · rintro l (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> decide
  · simp [saved,scan]
  intro i d pref
  exact element_spec f room (h.keep pref.keep) wide endFit i (x i) pref.idx
    ((pref.rest _ (Or.inr le_rfl)).trans (cells i))

end RAMLib.Random.Inverse

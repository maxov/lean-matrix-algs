module
public import Algorithms.Machine.Parameters.Online

/-! Extend a parameter context with a bounded loop counter. The two
additional words hold the limit and the increment across body calls. -/
@[expose] public section
noncomputable section
namespace RAMLib.Parameters
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Registers Online
variable {α : Type} {p r q : ℕ} {E : Context α p} {a b : α → Flat.Block r}
variable {n : α → ℕ}

abbrev Index {α : Type} (n : α → ℕ) := Σ x, Fin (n x)

def Context.indexed (E : Context α p) (n : α → ℕ) : Context (Index n) (p+3) where
  size := fun j => E.size j.1
  args := fun j i => if h : i.val < p then E.args j.1 ⟨i.val,h⟩
    else if i.val = p then j.2.val else if i.val = p+1 then n j.1 else 1

theorem Loaded.outer {j : Index n} {s : State r} {base : ℕ}
    (h : Loaded (E.indexed n) j base s) : Loaded E j.1 base s := by
  intro i l e
  simpa [Context.indexed,i.isLt] using h ⟨i.val,by omega⟩ l e

theorem Computes.indexed {v : α → Cell} (a : Computes E v) (n : α → ℕ) :
    Computes (E.indexed n) (fun j => v j.1) := by
  obtain ⟨k,hk⟩ := a
  refine ⟨k,fun r base dst before room => ?_⟩
  obtain ⟨c,hc⟩ := hk r base dst (by omega) room
  exact ⟨c,fun j w wide s loaded => hc j.1 w wide s loaded.outer⟩

theorem Word.indexed {f : α → ℕ} (a : Word E f) (n : α → ℕ) :
    Word (E.indexed n) (fun j => f j.1) := by
  obtain ⟨k,h⟩ := a.poly
  exact ⟨⟨k,fun j => h j.1⟩,a.eval.indexed n⟩

theorem Word.index (a : Word E n) :
    Word (E.indexed n) (fun j => j.2.val) := by
  let i : Fin (p+3) := ⟨p,by omega⟩
  have e : (fun j => (E.indexed n).args j i) = (fun j : Index n => j.2.val) := by
    funext j; simp [Context.indexed,i]
  rw [← e]
  apply Word.arg
  rw [e]
  exact (a.indexed n).poly.mono fun j => j.2.isLt.le

theorem Linked.scratch {x : α} {le : r ≤ q} {u : State r} {v : State q}
    (h : Linked E x le u v) (j : Fin q) (bound : r+p ≤ j.val) (z : Cell) :
    Linked E x le u (v.set j z) :=
  h.keep ((Keeps.set v j z).mono bound)

namespace Counter

structure Slots (p r q : ℕ) where
  idx : Fin q
  len : Fin q
  one : Fin q
  i : idx.val = r+p
  l : len.val = r+p+1
  o : one.val = r+p+2

structure Ready (E : Context α p) (x : α) (le : r ≤ q) (d : Slots p r q)
    (n i : ℕ) (u : State r) (v : State q) : Prop extends Linked E x le u v where
  idx : v.regs d.idx = .inl i
  len : v.regs d.len = .inl n
  one : v.regs d.one = .inl 1

theorem ready_iff {x : α} {le : r ≤ q} {d : Slots p r q} {i : ℕ} (lt : i < n x) :
    Ready E x le d (n x) i = Linked (E.indexed n) ⟨x,i,lt⟩ le := by
  have di := d.i
  have dl := d.l
  have do' := d.o
  funext u v
  apply propext
  constructor
  · intro h
    refine ⟨h.data,fun j k eq => ?_⟩
    simp only [Context.indexed]
    split
    · exact h.args _ k eq
    split
    · rw [show k = d.idx by apply Fin.ext; omega]; exact h.idx
    split
    · rw [show k = d.len by apply Fin.ext; omega]; exact h.len
    rw [show k = d.one by apply Fin.ext; omega]; exact h.one
  intro h
  refine ⟨⟨h.data,h.args.outer⟩,?_,?_,?_⟩
  · simpa [Context.indexed] using h.args ⟨p,by omega⟩ d.idx di
  · simpa [Context.indexed] using h.args ⟨p+1,by omega⟩ d.len (by simp [dl,Nat.add_assoc])
  · simpa [Context.indexed] using h.args ⟨p+2,by omega⟩ d.one (by simp [do',Nat.add_assoc])

end Counter
end RAMLib.Parameters

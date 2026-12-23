module
public import Algorithms.Structures.Sequence.SpineParts

/-! Each frame stores one or two sibling pointers. The next free
address is in register 24, and register 26 counts remaining levels. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.Spine
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup PathNode
variable {α : Type} {h b w p : ℕ} {a : Layout α} {g f q : Guide α}
variable {s t u : State} {x y z : Tree α h} {xs ys : List α}

variable {c : Carry α h} {d : ℕ}

def FrameAt (a : Layout α) (s : State) (p : ℕ) (c : Carry α h) :=
  s.mem p = .inl (first a c) ∧ s.mem (p+1) = .inl (second a c)

theorem FrameAt.keep (old : FrameAt a s p c) (e : Wrote a b xs g f s t (p+2))
    (low : limit a b ≤ p) : FrameAt a t p c :=
  ⟨(e.below p low (by omega)).trans old.1,(e.below _ (by omega) (by omega)).trans old.2⟩

theorem Wrote.group (e : Wrote a b xs g f s t p) (ok : Group a g s c)
    (ht : h < b) (dis : (groupKeys c).Disjoint xs) : Group a f t c := by
  cases c with
  | one x => exact e.keep ok ht dis
  | pair x y =>
    rw [group_pair] at dis
    exact ⟨e.keep ok.1 ht (fun _ h => dis (List.mem_append_left _ h)),
      e.keep ok.2 ht (fun _ h => dis (List.mem_append_right _ h))⟩

theorem below_limit (ok : Ready w b a g s)
    (regs : ∀ i : Fin 40, i.val ≤ 2 ∨ i = 12 ∨ i = 20 ∨ i = 22 → t.regs i = s.regs i)
    (mem : ∀ j < limit a b, t.mem j = s.mem j) :
    Ready w b a g t ∧ Wrote a b xs g g s t (limit a b) := by
  have order : a.start ≤ a.buffer b := Nat.le_add_right _ _
  have bound : a.buffer b ≤ limit a b := Nat.le_add_right _ _
  exact ⟨⟨⟨ok.init.space,⟨(regs 0 (by decide)).trans ok.init.setup.zero,
    (regs 1 (by decide)).trans ok.init.setup.one,(regs 2 (by decide)).trans ok.init.setup.step,
    (regs 12 (by decide)).trans ok.init.setup.pos⟩,(regs 22 (by decide)).trans ok.init.base,
    before ok.init.table (fun j hj => mem j (by omega))⟩,ok.arena,
    (regs 20 (by decide)).trans ok.base⟩,fun _ _ _ => rfl,
    fun n hn k _ j _ hi => mem j (by have := ok.arena.bound _ hn k; omega),fun j hj lj => by omega⟩

structure Stacked (w b : ℕ) (a : Layout α) (g : Guide α) (s t : State)
    (p d : ℕ) (x : Tree α h) (c : Carry α h) : Prop where
  ready : Ready w b a g t
  ptr : t.regs 15 = .inl (address a x)
  next : t.regs 24 = .inl (p+2)
  count : t.regs 26 = .inl d
  frame : FrameAt a t p c
  regs : ∀ i : Fin 40, 24 ≤ i.val → i ≠ 24 → i ≠ 26 → t.regs i = s.regs i
  mem : ∀ j < p, t.mem j = s.mem j
  upper : ∀ j ≥ p+2, t.mem j = s.mem j

def stash (i j k : Fin 40) : Code real 40 :=
  .seq (Record.emit 24 1 [j,k]) <|
  .seq (.op (.copy 15 i)) (.op (.alu .wordSub 26 ![26,1]))

theorem stash_spec (ok : Ready w b a g s) (ht : h < b)
    (low : limit a b ≤ p) (room : p+2 < 2^w) (fit : d+1 < 2^w)
    (sp : s.regs 24 = .inl p) (depth : s.regs 26 = .inl (d+1))
    {i j k : Fin 40} (ids : i.val < 6 ∧ j.val < 6 ∧ k.val < 6)
    (ptr : s.regs i = .inl (address a x)) (l : s.regs j = .inl (first a c))
    (r : s.regs k = .inl (second a c)) :
    ∃ t, Exec w (stash i j k) s t 6 ∧ Stacked w b a g s t p d x c := by
  obtain ⟨_,a₁,a₂⟩ := group_fit ok.arena ht c
  have good : Record.Valid w (K := ℝ) [.inl (first a c),.inl (second a c)] := by
    simp [Record.Valid,admissible,a₁,a₂]
  have one : s.regs 1 = .inl 1 := ok.init.setup.one
  obtain ⟨u,e,last,cell,regs,mem⟩ := Record.emit_spec [j,k] sp one (by decide) (by simp; omega)
    room (by simp [l,r]) good
  let t := (u.set 15 (.inl (address a x))).set 26 (.inl d)
  have keep (n : Fin 40) (hn : n ≠ 15) (h1 : n ≠ 24) (h2 : n ≠ 26) : t.regs n = s.regs n := by
    simp [t,Data.set,hn,h2,regs n h1]
  have same (n) (hn : n < p) : t.mem n = s.mem n := mem n (.inl hn)
  have run : Exec w (stash i j k) s t 6 :=
    e.seq ((exec_copy ((regs i (by omega)).trans ptr) (address_fit ok.arena ht x).2).seq
      (exec_wordSub (i := d+1) (j := 1) (by exact (regs 26 (by decide)).trans depth)
        (by exact (regs 1 (by decide)).trans one) fit (by omega)))
  have ready := (below_limit (xs := []) ok
    (fun n hn => keep n (by omega) (by omega) (by omega))
    (fun n hn => same n (by omega))).1
  exact ⟨t,run,⟨ready,rfl,last,rfl,⟨cell.1,cell.2.1⟩,
    fun n hn => keep n (by omega),same,fun j hj => mem j (.inr hj)⟩⟩

end RAMLib.Algebraic.Spine

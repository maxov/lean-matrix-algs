import Algorithms.Cut.Nonuniform.Mesh.Theory.Peak
import Algorithms.Cut.Nonuniform.Grid.Work
import Algorithms.Machine.IntegerSearch.Rounded

/-! A row of projected values and the raw distance table occupy the input.
Two new rows hold event positions and inner means. -/
namespace SC.MeshRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n w : ℕ} {s a b : Scores.State} {d : Fin n → Fin n → ℚ} {v : Fin n → ℚ}
    {r : ℚ} {x : Fin n}

def table (n : ℕ) := 3+n+1
def keys (n : ℕ) := table n+n*n
def inner (n : ℕ) := keys n+n
def row (i : Fin n) := table n+n*i.val

def slots : Fin 7 ↪ Fin 28 :=
  ⟨fun i => ⟨20+i.val,by omega⟩,fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

structure Layout (s : Scores.State) (w : ℕ) (d : Fin n → Fin n → ℚ) (v : Fin n → ℚ)
    (r : ℚ) (x : Fin n) : Prop where
  base : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  len : s.regs 2 = .inl n
  dest : s.regs 4 = .inl (keys n)
  next : s.regs 5 = .inl (inner n)
  unit : s.regs 7 = .inr 1
  two : s.regs 8 = .inr 2
  mat : s.regs 9 = .inl (table n)
  src : s.regs 10 = .inl 3
  atX : s.regs 11 = .inl (row x)
  radius : s.regs 12 = .inr r
  bound : s.regs 13 = .inr (4*r)
  size : s.regs 27 = .inl (n*n)
  room : inner n+n < 2^w
  vec : ArrayAt s w 3 v
  dist : ArrayAt s w (table n) (flat (Matrix.of d))

theorem Layout.keep {R : Set (Fin 28)} (h : Layout s w d v r x)
    (fr : Frame R ∅ s a) (safe : ∀ i ∈ R, i = 3 ∨ i = 6 ∨ (14 ≤ i ∧ i < 27)) :
    Layout a w d v r x := by
  have eq (i : Fin 28) (hi : ¬ (i = 3 ∨ i = 6 ∨ (14 ≤ i ∧ i < 27))) :=
    fr.reg i (fun bad => hi (safe i bad))
  exact ⟨(eq 0 (by decide)).trans h.base,(eq 1 (by decide)).trans h.one,
    (eq 2 (by decide)).trans h.len,(eq 4 (by decide)).trans h.dest,
    (eq 5 (by decide)).trans h.next,(eq 7 (by decide)).trans h.unit,
    (eq 8 (by decide)).trans h.two,(eq 9 (by decide)).trans h.mat,
    (eq 10 (by decide)).trans h.src,(eq 11 (by decide)).trans h.atX,
    (eq 12 (by decide)).trans h.radius,(eq 13 (by decide)).trans h.bound,
    (eq 27 (by decide)).trans h.size,h.room,h.vec.keep fr.mem_eq,h.dist.keep fr.mem_eq⟩

theorem Layout.cell (h : Layout s w d v r x) (i j : Fin n) :
    s.mem (row i+j.val) = .inr (d i j) := by
  have e := h.dist.cell (finProdFinEquiv (i,j))
  rw [flat_apply] at e
  change s.mem (table n+(j.val+n*i.val)) = _ at e
  rwa [row,Nat.add_assoc,add_comm (n*i.val)]

theorem Layout.fits (h : Layout s w d v r x) (i j : Fin n) :
    row i + j.val < 2^w := by
  have := h.dist.fit
  have := offset_lt i j
  unfold row
  omega

structure Ready (s : Scores.State) (w : ℕ) (d : Fin n → Fin n → ℚ) (v : Fin n → ℚ)
    (r : ℚ) (x : Fin n) : Prop extends Layout s w d v r x where
  meshLen : s.regs 6 = .inr (mesh d r : ℚ)
  delta : s.regs 14 = .inr (r / mesh d r)

theorem Ready.keep {R : Set (Fin 28)} (h : Ready s w d v r x)
    (fr : Frame R ∅ s a) (safe : ∀ i ∈ R, i = 3 ∨ (15 ≤ i ∧ i < 27)) : Ready a w d v r x :=
  ⟨h.toLayout.keep fr (fun i hi => by have := safe i hi; omega),
    (fr.reg 6 (fun bad => by have := safe 6 bad; omega)).trans h.meshLen,
    (fr.reg 14 (fun bad => by have := safe 14 bad; omega)).trans h.delta⟩

end SC.MeshRAM

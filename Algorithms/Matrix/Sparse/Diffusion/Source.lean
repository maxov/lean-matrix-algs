import Algorithms.Matrix.Sparse.Encoding
import Algorithms.Machine.Record.Writer
import Algorithms.Machine.Memory.Protected

/-! Stream a symmetrized, normalized COO operator into the gap
between a vector of row masses and a square coordinate table. -/
noncomputable section
namespace MatrixAlgorithms.COO.Diffusion
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
variable {w n z q a p b : ℕ} {s t : D} {A : COO n n z} {d : Vec n}

def saved : List Reg := [0,1,12,14,15,16,17,18,19,22]

structure Source (w q a : ℕ) (A : COO n n z) (d : Vec n) (s : D) : Prop where
  fit : a+height z < 2^w
  wide : z+z+n < 2^w
  size : q+n ≤ a
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  count : s.regs 12 = .inl z
  dim : s.regs 14 = .inl n
  row : s.regs 15 = .inl (a+1)
  col : s.regs 16 = .inl (a+columns z)
  val : s.regs 17 = .inl (a+weights z)
  mass : s.regs 18 = .inl q
  total : s.regs 19 = .inl (z+z+n)
  base : s.regs 22 = .inl a
  mat : Arrays s (a+1) (a+columns z) (a+weights z) A
  vec : Holds s q d

local notation "src" => Source w q a A d
local notation "emit" => Record.Writer w (4 : Reg) (q+n) a src

theorem Source.bounds (h : src s) :
    q+n ≤ a ∧ a+1+z < 2^w ∧ a+columns z+z < 2^w ∧ a+weights z+z < 2^w := by
  have := h.fit
  have := h.size
  unfold height weights columns at *
  omega

theorem Source.after {c : Block} (h : src s) (go : ExecWithin w c s t b)
    (regs : saved.all fun j => c.ops.all fun o => decide (Frame.destination o ≠ some j))
    (lo : q+n ≤ p) {k : ℕ} (hi : p+k ≤ a) (fr : Outside s t p k) : src t := by
  have keep := Frame.savedList go _ regs
  have := h.bounds
  refine ⟨h.fit,h.wide,h.size,(keep 0 (by decide)).trans h.zero,(keep 1 (by decide)).trans h.one,
    (keep 12 (by decide)).trans h.count,(keep 14 (by decide)).trans h.dim,
    (keep 15 (by decide)).trans h.row,(keep 16 (by decide)).trans h.col,
    (keep 17 (by decide)).trans h.val,(keep 18 (by decide)).trans h.mass,
    (keep 19 (by decide)).trans h.total,(keep 22 (by decide)).trans h.base,
    ⟨fun j => (fr _ (by omega)).trans (h.mat.row j),fun j => (fr _ (by omega)).trans (h.mat.col j),
      fun j => (fr _ (by omega)).trans (h.mat.weight j)⟩,fun j => (fr _ (by omega)).trans (h.vec j)⟩

def advance (body : Block) : Block := .seq body (.op (.alu .wordAdd 4 ![4,2]))

theorem advance_spec {body : Block} {cells : Cells} {k : ℕ} (len : cells.length = k)
    (regs : saved.all fun j => body.ops.all fun o => decide (Frame.destination o ≠ some j))
    (write : ∀ p s, src s → s.regs 4 = .inl p → q+n ≤ p → p+k ≤ a →
      ∃ t, ExecWithin w body s t b ∧ t.regs 4 = .inl p ∧ t.regs 2 = .inl k ∧
        OutputsSlice t.mem p cells ∧ Outside s t p k) :
    emit (advance body) cells (b+1) := by
  intro p s lo hi h dst
  rw [len] at hi ⊢
  obtain ⟨t,go,out,size,data,rest⟩ := write p s h dst lo hi
  have := h.fit
  have next := exec_wordAdd (dst := 4) out size (by omega : p+k < 2^w)
  have run := go.seq next.within
  refine ⟨_,run,h.after run ?_ lo hi rest,rfl,data,rest⟩
  simpa [Cslib.Program.Code.ops,saved,Frame.destination] using regs

end MatrixAlgorithms.COO.Diffusion

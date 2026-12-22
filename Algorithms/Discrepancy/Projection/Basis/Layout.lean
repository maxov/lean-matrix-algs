import Algorithms.Discrepancy.Projection.Theory.Basis.Prefix
import Algorithms.Matrix.Rational.Product
import Algorithms.Machine.RAM.Registers
import Algorithms.Machine.Algebraic.Transfer

/-! The caller chooses an input pointer and output base. The output
is a length-prefixed membership vector followed by a dense table.
All Gram tests share one workspace beyond the largest possible table. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p b w i j k : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n}
    {S : Finset (Fin n)}

abbrev Q := ordered ℚ
abbrev X := Data Q 48
abbrev Prog := Code Q 48

def bank : Fin 24 ↪ Fin 48 := Fin.castLEEmb (by decide)
abbrev view (s : X) := Registers.view bank s
abbrev lift (c : Code Q 24) := Registers.rename bank c

theorem high (s : X) (t : Data Q 24) (i : Fin 48) (hi : 24 ≤ i) :
    (Registers.merge bank s t).regs i = s.regs i :=
  Registers.other bank s t i (fun j eq => by
    have h : j.val = i.val := congrArg Fin.val eq
    omega)

def start (b n : ℕ) := b+1+n+3
def workBase (b n d : ℕ) := start b n+n*d
def free (b n d : ℕ) := workBase b n d+gramSpace n d

structure Layout (w p b n d : ℕ) : Prop where
  sep : p+n*d ≤ b
  room : free b n d < 2^w
  cols : d < 2^w
  terms : n*n*d < 2^w

theorem Layout.fit (h : Layout w p b n d) : workBase b n d < 2^w :=
  (Nat.le_add_right ..).trans_lt h.room

theorem Layout.rows (h : Layout w p b n d) : n < 2^w := by
  have := h.fit
  unfold workBase start at this
  omega

theorem card_le (S : Finset (Fin n)) : S.card ≤ n := by
  simpa using Finset.card_le_univ S

theorem Layout.rank (h : Layout w p b n d) (S : Finset (Fin n)) :
    GramLayout w S.card d (start b n) (workBase b n d) := by
  have le := card_le S
  refine ⟨Nat.add_le_add_left (Nat.mul_le_mul_right d le) _,h.cols,?_,?_⟩
  · apply lt_of_le_of_lt _ h.room
    unfold free gramSpace Elimination.scratch
    gcongr
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul le le)).trans_lt h.terms

structure Header (s : X) (p b n d : ℕ) : Prop where
  base : s.regs 24 = .inl b
  one : s.regs 25 = .inl 1
  rows : s.regs 26 = .inl n
  cols : s.regs 27 = .inl d
  src : s.regs 28 = .inl p
  flags : s.regs 29 = .inl (b+1)
  dest : s.regs 30 = .inl (start b n)
  tmp : s.regs 33 = .inl (workBase b n d)

variable {s t : X}

def Fixed (s t : X) := ∀ r : Fin 48, 24 ≤ r → r ≤ 30 ∨ r = 33 → t.regs r = s.regs r

theorem Header.keep (h : Header s p b n d) (f : Fixed s t) : Header t p b n d :=
  ⟨(f 24 (by decide) (by decide)).trans h.base,
    (f 25 (by decide) (by decide)).trans h.one,
    (f 26 (by decide) (by decide)).trans h.rows,
    (f 27 (by decide) (by decide)).trans h.cols,
    (f 28 (by decide) (by decide)).trans h.src,
    (f 29 (by decide) (by decide)).trans h.flags,
    (f 30 (by decide) (by decide)).trans h.dest,
    (f 33 (by decide) (by decide)).trans h.tmp⟩

structure Cursor (s : X) (b n d i k : ℕ) : Prop where
  size : s.regs 31 = .inl k
  tail : s.regs 32 = .inl (start b n+k*d)
  idx : s.regs 34 = .inl i

theorem Cursor.keep (h : Cursor s b n d i k)
    (f : ∀ r : Fin 48, 24 ≤ r → t.regs r = s.regs r) : Cursor t b n d i k :=
  ⟨(f 31 (by decide)).trans h.size,(f 32 (by decide)).trans h.tail,(f 34 (by decide)).trans h.idx⟩

abbrev Packed (s : X) (w b : ℕ) (J : Matrix (Fin n) (Fin d) ℚ) (S : Finset (Fin n)) :=
  ArrayAt s w (start b n) (flat (packedRows J S))

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM

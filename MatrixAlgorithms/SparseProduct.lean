import MatrixAlgorithms.Indexed
import MatrixAlgorithms.Sparse

/-! Coordinate-list multiplication on Frontier's exact-real machine. The
destination is set to zero before the first entry is read. Stored zeros,
parallel entries and isolated rows follow the same execution rule. -/

namespace MatrixAlgorithms.COO
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel Matrix
noncomputable section

variable {m n z w r c v q p : ℕ} {s : D} {A : COO m n z} {x : Vec n}

structure Arrays (s : D) (r c v : ℕ) (A : COO m n z) : Prop where
  row : Indices s r A.row
  col : Indices s c A.col
  weight : Holds s v A.value

/-- A transpose view only exchanges the roles of the two index arrays. -/
theorem Arrays.swap (h : Arrays s r c v A) : Arrays s c r v A.swap :=
  ⟨h.col, h.row, h.weight⟩

/-- Register 4 is the destination. Registers 7, 5 and 6 point at the rows,
columns and weights, and register 12 points at the right operand. -/
structure Pointers (s : D) (z r c v q p : ℕ) : Prop extends Bounds s z where
  rows : s.regs 7 = .inl r
  cols : s.regs 5 = .inl c
  weights : s.regs 6 = .inl v
  vec : s.regs 12 = .inl q
  dest : s.regs 4 = .inl p

def contribution : Block :=
  .seq (loadAt 9 10 7 3) <| .seq (loadAt 8 10 5 3) <|
  .seq (loadAt 8 10 12 8) <| .seq (loadAt 11 10 6 3) (.op (.alu .mul 8 ![11,8]))

theorem accumulate {y : Vec m} (ptr : Pointers s z r c v q p)
    (mat : Arrays s r c v A) (vec : Holds s q x) (init : Holds s p y)
    (hr : r+z ≤ p) (hc : c+z ≤ p) (hv : v+z ≤ p) (hq : q+n ≤ p) (room : p+m < 2^w) :
    ∃ t, ExecWithin w (scatter contribution) s t (1 + (z*16+2)) ∧
      Holds t p (y + A.matrix *ᵥ x) ∧ Keep s t ∧ Outside s t p m := by
  have eq : y + A.matrix *ᵥ x = scattered A.row (fun j => A.value j * x (A.col j)) y := by
    funext i
    rw [Pi.add_apply, mul_apply]
    rfl
  rw [eq]
  apply scatter_spec (b := 9) _ _ _ ptr.toBounds ptr.dest (by omega) room.le init
  intro j d keep rest idx
  have row := exec_loadWordAt (dst := 9) (tmp := 10) ((keep 7 (by decide)).trans ptr.rows) idx
    (by omega : r+j.val < 2^w) (by omega : (A.row j).val < 2^w)
    ((rest _ (by omega)).trans (mat.row j))
  let d₁ := (d.set 10 (.inl (r+j.val))).set 9 (.inl (A.row j).val)
  have col := exec_loadWordAt (s := d₁) (dst := 8) (tmp := 10) (base := 5) (index := 3)
    (a := c) (i := j.val) (by exact (keep 5 (by decide)).trans ptr.cols) (by exact idx)
    (by omega : c+j.val < 2^w) (by omega : (A.col j).val < 2^w)
    ((rest _ (by omega)).trans (mat.col j))
  let d₂ := (d₁.set 10 (.inl (c+j.val))).set 8 (.inl (A.col j).val)
  have read := exec_loadFieldAt (s := d₂) (dst := 8) (tmp := 10) (base := 12) (index := 8)
    (a := q) (i := (A.col j).val) (by exact (keep 12 (by decide)).trans ptr.vec) rfl
    (by omega : q+(A.col j).val < 2^w) ((rest _ (by omega)).trans (vec (A.col j)))
  let d₃ := (d₂.set 10 (.inl (q+(A.col j).val))).set 8 (.inr (x (A.col j)))
  have value := exec_loadFieldAt (s := d₃) (dst := 11) (tmp := 10) (base := 6) (index := 3)
    (a := v) (i := j.val) (by exact (keep 6 (by decide)).trans ptr.weights) (by exact idx)
    (by omega : v+j.val < 2^w) ((rest _ (by omega)).trans (mat.weight j))
  refine ⟨_, (row.seq (col.seq (read.seq (value.seq
    (exec_mul (dst := 8) (a := 11) (b := 8) (x := A.value j) (y := x (A.col j)) rfl rfl))))).within,
    rfl, rfl, idx, ?_, rfl⟩
  intro l hl
  obtain ⟨_, h8, h9, h10, h11⟩ := protected_ne hl
  simp [d₃, d₂, d₁, Data.set, h8, h9, h10, h11]

def product : Block :=
  .seq (.op (.const 8 (.rational 0))) <|
  .seq (alloc 13 14 15 1 8) (scatter contribution)

/-- The cursor in 13 starts at the destination and returns its end. Only
the output vector and registers 3, 8–11, 13 and 15 can change. -/
theorem product_spec (ptr : Pointers s z r c v q p) (cur : s.regs 13 = .inl p)
    (rows : s.regs 14 = .inl m) (mat : Arrays s r c v A) (vec : Holds s q x)
    (hr : r+z ≤ p) (hc : c+z ≤ p) (hv : v+z ≤ p) (hq : q+n ≤ p) (room : p+m < 2^w) :
    ∃ t, ExecWithin w product s t (4*m + 16*z + 7) ∧ Holds t p (A.matrix *ᵥ x) ∧
      t.regs 13 = .inl (p+m) ∧ Frame (M := real) {3,8,9,10,11,13,15} (Set.Ico p (p+m)) s t := by
  have clear := exec_zero (s := s) (w := w) (dst := 8)
  obtain ⟨d, run, endPtr, _, zeros, frame⟩ := alloc_spec (s := s.set 8 (.inr 0))
    (ptr := 13) (len := 14) (limit := 15) (one := 1) (value := 8)
    (base := p) (n := m) (v := .inr 0) cur rows ptr.one rfl room rfl
    (by decide) (by decide) (by decide)
  have regs (l : Reg) (safe : l ∉ ({8,13,15} : Set Reg)) : d.regs l = s.regs l := by
    simp at safe
    exact (frame.reg l (by simp [safe])).trans (Function.update_of_ne safe.1 _ _)
  have live : Pointers d z r c v q p :=
    ⟨⟨(regs 1 (by decide)).trans ptr.one, (regs 2 (by decide)).trans ptr.len⟩,
      (regs 7 (by decide)).trans ptr.rows, (regs 5 (by decide)).trans ptr.cols,
      (regs 6 (by decide)).trans ptr.weights, (regs 12 (by decide)).trans ptr.vec,
      (regs 4 (by decide)).trans ptr.dest⟩
  have before (i : ℕ) (hi : i < p) : d.mem i = s.mem i := frame.mem i (by simp; omega)
  have data : Arrays d r c v A :=
    ⟨fun i => (before _ (by omega)).trans (mat.row i),
     fun i => (before _ (by omega)).trans (mat.col i),
     fun i => (before _ (by omega)).trans (mat.weight i)⟩
  obtain ⟨t, exec, out, keep, rest⟩ := accumulate (x := x) (y := 0) live data
    (fun i => (before _ (by omega)).trans (vec i)) (fun i => zeros i i.isLt) hr hc hv hq room
  rw [zero_add] at out
  refine ⟨t, (clear.within.seq (run.seq exec)).mono (by omega), out,
    (keep 13 (by decide)).trans endPtr, ?_, ?_⟩
  · intro i hi
    simp at hi
    have ok : Protected i := by
      unfold Protected
      obtain ⟨a,b,c,d,e,_⟩ := hi
      exact ⟨a, by omega⟩
    exact (keep i ok).trans (regs i (by simp; tauto))
  · intro i hi
    exact (rest i (by simp at hi; omega)).trans (frame.mem i hi)

end
end MatrixAlgorithms.COO

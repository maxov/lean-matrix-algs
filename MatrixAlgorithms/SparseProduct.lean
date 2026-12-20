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

theorem Pointers.keep {d : D} (ptr : Pointers s z r c v q p) (keep : Keep s d) :
    Pointers d z r c v q p :=
  ⟨⟨(keep 1 (by decide)).trans ptr.one,(keep 2 (by decide)).trans ptr.len⟩,
    (keep 7 (by decide)).trans ptr.rows,(keep 5 (by decide)).trans ptr.cols,
    (keep 6 (by decide)).trans ptr.weights,(keep 12 (by decide)).trans ptr.vec,
    (keep 4 (by decide)).trans ptr.dest⟩

theorem Arrays.keep {d : D} {len : ℕ} (mat : Arrays s r c v A)
    (rest : Outside s d p len) (hr : r+z ≤ p) (hc : c+z ≤ p) (hv : v+z ≤ p) :
    Arrays d r c v A :=
  ⟨fun i => (rest _ (by omega)).trans (mat.row i),
   fun i => (rest _ (by omega)).trans (mat.col i),
   fun i => (rest _ (by omega)).trans (mat.weight i)⟩

def contribution (ix : Reg) : Block :=
  .seq (loadAt 9 10 7 ix) <| .seq (loadAt 8 10 5 ix) <|
  .seq (loadAt 8 10 12 8) <| .seq (loadAt 11 10 6 ix) (.op (.alu .mul 8 ![11,8]))

/-- A single coordinate can read a vector that has already been updated.
Register 3 is the loop counter. A separate index permits reverse traversal. -/
theorem contribution_spec {ix : Reg} (ptr : Pointers s z r c v q p)
    (mat : Arrays s r c v A) (vec : Holds s q x) (j : Fin z)
    (idx : s.regs ix = .inl j.val) (live : ix ≠ 8 ∧ ix ≠ 9 ∧ ix ≠ 10)
    (hr : r+z ≤ 2^w) (hc : c+z ≤ 2^w) (hv : v+z ≤ 2^w)
    (hq : q+n ≤ 2^w) (hm : m ≤ 2^w) :
    ∃ e, ExecWithin w (contribution ix) s e 9 ∧ e.regs 9 = .inl (A.row j).val ∧
      e.regs 8 = .inr (A.value j * x (A.col j)) ∧ e.regs 3 = s.regs 3 ∧
      Keep s e ∧ e.mem = s.mem := by
  obtain ⟨h8,h9,h10⟩ := live
  have row := exec_loadWordAt (dst := 9) (tmp := 10) ptr.rows idx
    (by omega : r+j.val < 2^w) (by omega : (A.row j).val < 2^w)
    (mat.row j)
  let d₁ := (s.set 10 (.inl (r+j.val))).set 9 (.inl (A.row j).val)
  have col := exec_loadWordAt (s := d₁) (dst := 8) (tmp := 10) (base := 5) (index := ix)
    (a := c) (i := j.val) (by exact ptr.cols) (by simp [d₁,Data.set,h9,h10,idx])
    (by omega : c+j.val < 2^w) (by omega : (A.col j).val < 2^w)
    (mat.col j)
  let d₂ := (d₁.set 10 (.inl (c+j.val))).set 8 (.inl (A.col j).val)
  have read := exec_loadFieldAt (s := d₂) (dst := 8) (tmp := 10) (base := 12) (index := 8)
    (a := q) (i := (A.col j).val) (by exact ptr.vec) rfl
    (by omega : q+(A.col j).val < 2^w) (vec (A.col j))
  let d₃ := (d₂.set 10 (.inl (q+(A.col j).val))).set 8 (.inr (x (A.col j)))
  have value := exec_loadFieldAt (s := d₃) (dst := 11) (tmp := 10) (base := 6) (index := ix)
    (a := v) (i := j.val) (by exact ptr.weights) (by simp [d₃,d₂,d₁,Data.set,h8,h9,h10,idx])
    (by omega : v+j.val < 2^w) (mat.weight j)
  refine ⟨_, (row.seq (col.seq (read.seq (value.seq
    (exec_mul (dst := 8) (a := 11) (b := 8) (x := A.value j) (y := x (A.col j)) rfl rfl))))).within,
    rfl, rfl, rfl, ?_, rfl⟩
  intro l hl
  obtain ⟨_, h8, h9, h10, h11⟩ := protected_ne hl
  simp [d₃, d₂, d₁, Data.set, h8, h9, h10, h11]

theorem accumulate {y : Vec m} (ptr : Pointers s z r c v q p)
    (mat : Arrays s r c v A) (vec : Holds s q x) (init : Holds s p y)
    (hr : r+z ≤ p) (hc : c+z ≤ p) (hv : v+z ≤ p) (hq : q+n ≤ p) (room : p+m < 2^w) :
    ∃ t, ExecWithin w (scatter (contribution 3)) s t (1 + (z*16+2)) ∧
      Writes w (scatter (contribution 3)) s p m ∧
      Holds t p (y + A.matrix *ᵥ x) ∧ Keep s t ∧ Outside s t p m := by
  have eq : y + A.matrix *ᵥ x = scattered A.row (fun j => A.value j * x (A.col j)) y := by
    funext i
    rw [Pi.add_apply, mul_apply]
    rfl
  rw [eq]
  apply scatter_spec (b := 9) _ _ _ ptr.toBounds ptr.dest (by omega) room.le init rfl
  intro j d keep rest idx
  have ptr' := ptr.keep keep
  have mat' := mat.keep rest hr hc hv
  have vec' : Holds d q x := fun i => (rest _ (by omega)).trans (vec i)
  obtain ⟨e,run,row,val,same,k,mem⟩ := contribution_spec ptr' mat' vec' j idx (by decide)
    (by omega : r+z ≤ 2^w) (by omega) (by omega) (by omega) (by omega)
  exact ⟨_,run,row,val,same.trans idx,k,mem⟩

def product : Block := zeroScatter (contribution 3)

/-- The cursor in 13 starts at the destination and returns its end. Only
the output vector and registers 3, 8–11 and 13 can change. -/
theorem product_spec (ptr : Pointers s z r c v q p) (cur : s.regs 13 = .inl p)
    (rows : s.regs 14 = .inl m) (mat : Arrays s r c v A) (vec : Holds s q x)
    (hr : r+z ≤ p) (hc : c+z ≤ p) (hv : v+z ≤ p) (hq : q+n ≤ p) (room : p+m < 2^w) :
    ∃ t, ExecWithin w product s t (4*m + 16*z + 7) ∧ Writes w product s p m ∧
      Holds t p (A.matrix *ᵥ x) ∧
      t.regs 13 = .inl (p+m) ∧ Frame (M := real) {3,8,9,10,11,13} (Set.Ico p (p+m)) s t := by
  apply zeroScatter_spec cur rows ptr.one room
  intro d regs before zeros
  have live : Pointers d z r c v q p :=
    ⟨⟨(regs 1 (by decide)).trans ptr.one, (regs 2 (by decide)).trans ptr.len⟩,
      (regs 7 (by decide)).trans ptr.rows, (regs 5 (by decide)).trans ptr.cols,
      (regs 6 (by decide)).trans ptr.weights, (regs 12 (by decide)).trans ptr.vec,
      (regs 4 (by decide)).trans ptr.dest⟩
  have data : Arrays d r c v A :=
    ⟨fun i => (before _ (by omega)).trans (mat.row i),
     fun i => (before _ (by omega)).trans (mat.col i),
     fun i => (before _ (by omega)).trans (mat.weight i)⟩
  obtain ⟨t, exec, safe, out, keep, rest⟩ := accumulate (x := x) (y := 0) live data
    (fun i => (before _ (by omega)).trans (vec i)) zeros hr hc hv hq room
  rw [zero_add] at out
  rw [Nat.mul_comm z 16] at exec
  exact ⟨t,exec,safe,out,keep,rest⟩

end
end MatrixAlgorithms.COO

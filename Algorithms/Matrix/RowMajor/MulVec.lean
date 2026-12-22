import Algorithms.Matrix.RowMajor.ProductKernel

/-! Apply a contiguous row-major matrix without converting it to a list of rows.
The column index is only computed for an actual matrix entry. -/
namespace MatrixAlgorithms.Dense
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {m n w p q u : ℕ} {s : D} {A : Mat m n} {x : Vec n}

def contribution : Block :=
  .seq (.op (.alu .wordDiv 9 ![3,12])) <| .seq (.op (.alu .wordMod 10 ![3,12])) <|
  .seq (loadAt 8 8 6 3) <| .seq (loadAt 11 11 5 10) (.op (.alu .mul 8 ![8,11]))

structure RowArgs (s : D) (p q u m n : ℕ) : Prop extends Bounds s (m*n) where
  out : s.regs 4 = .inl u
  vec : s.regs 5 = .inl q
  mat : s.regs 6 = .inl p
  cols : s.regs 12 = .inl n
  cur : s.regs 13 = .inl u
  rows : s.regs 14 = .inl m

theorem apply_spec (h : RowArgs s p q u m n)
    (data : Holds s p (flat A)) (rhs : Holds s q x)
    (hp : p+m*n ≤ u) (hq : q+n ≤ u) (room : u+m < 2^w) :
    ∃ t, Exec w (zeroScatter contribution) s t (4*m + m*n*14 + 7) ∧
      Writes w (zeroScatter contribution) s u m ∧
      Holds t u (A *ᵥ x) ∧ t.regs 13 = .inl (u+m) ∧
      Frame (M := real) {3,8,9,10,11,13} (Set.Ico u (u+m)) s t := by
  apply zeroScatter_spec h.cur h.rows h.one room
  intro d regs before zeros
  have hdr : Bounds d (m*n) :=
    ⟨(regs 1 (by decide)).trans h.one,(regs 2 (by decide)).trans h.len⟩
  have eq := grouped (fun (i : Fin m) (j : Fin n) => A i j * x j)
  rw [show A *ᵥ x = fun i => ∑ j, A i j * x j from rfl,← eq]
  apply scatter_spec (b := 7) _ _ _ hdr ((regs 4 (by decide)).trans h.out)
    (by omega) room.le zeros rfl
  intro l e keep rest idx
  let j := l.modNat
  have cols := (keep 12 (by decide)).trans ((regs 12 (by decide)).trans h.cols)
  have mat := (keep 6 (by decide)).trans ((regs 6 (by decide)).trans h.mat)
  have vec := (keep 5 (by decide)).trans ((regs 5 (by decide)).trans h.vec)
  have read (z) (lt : z < u) : e.mem z = s.mem z :=
    (rest _ (.inl lt)).trans (before _ (.inl lt))
  have a := (read _ (by omega : p+l.val < u)).trans (data l)
  have b := (read _ (by omega : q+j.val < u)).trans (rhs j)
  have pos := Nat.zero_lt_of_lt j.isLt
  have hn : n < 2^w := by omega
  have hl : l.val < 2^w := by omega
  unfold contribution
  refine ⟨_,thenDo 6 (exec_wordDiv idx cols hl hn pos) <|
    thenDo 5 (exec_wordMod (i := l.val) (j := n) (by exact idx) (by exact cols) hl hn pos) <|
    thenDo 3 (exec_loadFieldAt (a := p) (i := l.val) (by exact mat) (by exact idx) (by omega) a) <|
    thenDo 1 (exec_loadFieldAt (a := q) (i := j.val) (by exact vec) rfl (by omega) b)
      (exec_mul (x := flat A l) (y := x j) rfl rfl),rfl,rfl,idx,?_,rfl⟩
  intro r hr
  obtain ⟨_,h8,h9,h10,h11⟩ := protected_ne hr
  simp [Data.set,h8,h9,h10,h11]

end
end MatrixAlgorithms.Dense

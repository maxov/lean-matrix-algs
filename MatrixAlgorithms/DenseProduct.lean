import MatrixAlgorithms.RowMajor
import MatrixAlgorithms.Scatter

/-! A single scatter of m k n contributions into m k zero-initialized cells.
A zero inner dimension bypasses the index arithmetic entirely. -/
namespace MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

variable {m n k w p q u : ℕ} {s : D} {A : Mat m n} {B : Mat n k}

theorem grouped {r : ℕ} (v : Fin r → Fin n → ℝ) :
    scattered (fun l : Fin (r*n) => l.divNat)
      (fun l => v l.divNat l.modNat) 0 = fun i => ∑ j, v i j := by
  funext i
  unfold scattered
  rw [Pi.zero_apply, zero_add]
  let e : Fin r × Fin n ≃ Fin (r*n) := finProdFinEquiv
  change (∑ l, if i = (e.symm l).1 then v (e.symm l).1 (e.symm l).2 else 0) = _
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]
  rw [Finset.sum_comm]
  simp

def term : Block :=
  .seq (.op (.alu .wordDiv 9 ![3,12])) <| .seq (.op (.alu .wordDiv 11 ![9,17])) <|
  .seq (.op (.alu .wordMul 11 ![12,11])) <| .seq (.op (.alu .wordMod 10 ![3,12])) <|
  .seq (.op (.alu .wordAdd 11 ![10,11])) <| .seq (loadAt 8 8 5 11) <|
  .seq (.op (.alu .wordMod 11 ![9,17])) <| .seq (.op (.alu .wordMul 10 ![17,10])) <|
  .seq (.op (.alu .wordAdd 11 ![11,10])) <| .seq (loadAt 11 10 6 11)
    (.op (.alu .mul 8 ![8,11]))

structure Pointers (s : D) (p q u m n k : ℕ) : Prop extends Bounds s (m*k*n) where
  out : s.regs 4 = .inl u
  left : s.regs 5 = .inl p
  right : s.regs 6 = .inl q
  width : s.regs 12 = .inl n
  cols : s.regs 17 = .inl k

theorem accumulate (ptr : Pointers s p q u m n k)
    (left : Holds s p (flat A)) (right : Holds s q (flat B)) (zero : Holds s u (0 : Vec (m*k)))
    (hm : m < 2^w) (hp : p+m*n ≤ u) (hq : q+n*k ≤ u) (hn : n < 2^w) (hk : k < 2^w)
    (room : u+m*k < 2^w) (fit : m*k*n < 2^w) :
    ∃ t, ExecWithin w (scatter term) s t (1+(m*k*n*20+2)) ∧
      Writes w (scatter term) s u (m*k) ∧
      Holds t u (flat (A*B)) ∧ Keep s t ∧ Outside s t u (m*k) := by
  have eq := grouped (fun (ij : Fin (m*k)) (j : Fin n) => A ij.divNat j * B j ij.modNat)
  have result : flat (A*B) = fun ij => ∑ j, A ij.divNat j * B j ij.modNat :=
    funext fun _ => Matrix.mul_apply
  rw [result, ← eq]
  apply scatter_spec (b := 13) _ _ _ ptr.toBounds ptr.out fit room.le zero rfl
  intro l d keep rest idx
  let ij := l.divNat
  let i := ij.divNat
  let c := ij.modNat
  let j := l.modNat
  have width := (keep 12 (by decide)).trans ptr.width
  have cols := (keep 17 (by decide)).trans ptr.cols
  have a := offset_lt i j
  have b := offset_lt j c
  have hl := l.isLt.trans fit
  have hij : ij.val < 2^w := by omega
  have pos := Nat.zero_lt_of_lt j.isLt
  have kc := Nat.zero_lt_of_lt c.isLt
  have x := (rest _ (show p+(j.val+n*i.val) < u ∨ _ by omega)).trans (cell left i j)
  have y := (rest _ (show q+(c.val+k*j.val) < u ∨ _ by omega)).trans (cell right j c)
  unfold term
  refine ⟨_, Cslib.Program.Exec.within <| thenDo 12 (exec_wordDiv idx width hl hn pos) <|
    thenDo 11 (exec_wordDiv (i := ij.val) (j := k) rfl (by exact cols) hij hk kc) <|
    thenDo 10 (exec_wordMul (i := n) (j := i.val) (by exact width) rfl hn (i.isLt.trans hm) (by omega)) <|
    thenDo 9 (exec_wordMod (i := l.val) (j := n) (by exact idx) (by exact width) hl hn pos) <|
    thenDo 8 (exec_wordAdd (u := j.val) (v := n*i.val) rfl rfl (by omega)) <|
    thenDo 6 (exec_loadFieldAt (a := p) (i := j.val+n*i.val) (by exact (keep 5 (by decide)).trans ptr.left)
      rfl (by omega) x) <|
    thenDo 5 (exec_wordMod (i := ij.val) (j := k) rfl (by exact cols) hij hk kc) <|
    thenDo 4 (exec_wordMul (i := k) (j := j.val) (by exact cols) rfl hk (j.isLt.trans hn) (by omega)) <|
    thenDo 3 (exec_wordAdd (u := c.val) (v := k*j.val) rfl rfl (by omega)) <|
    thenDo 1 (exec_loadFieldAt (a := q) (i := c.val+k*j.val) (by exact (keep 6 (by decide)).trans ptr.right)
      rfl (by omega) y)
      (exec_mul (x := A i j) (y := B j c) rfl rfl), rfl,rfl,idx,?_,rfl⟩
  intro r hr
  obtain ⟨_,h8,h9,h10,h11⟩ := protected_ne hr
  simp [Data.set,h8,h9,h10,h11]

theorem product_spec (ptr : Pointers s p q u m n k)
    (cur : s.regs 13 = .inl u) (len : s.regs 14 = .inl (m*k))
    (left : Holds s p (flat A)) (right : Holds s q (flat B))
    (hm : m < 2^w) (hp : p+m*n ≤ u) (hq : q+n*k ≤ u) (hn : n < 2^w) (hk : k < 2^w)
    (room : u+m*k < 2^w) (fit : m*k*n < 2^w) :
    ∃ t, ExecWithin w (zeroScatter term) s t (4*(m*k) + m*k*n*20 + 7) ∧
      Writes w (zeroScatter term) s u (m*k) ∧
      Holds t u (flat (A*B)) ∧ t.regs 13 = .inl (u+m*k) ∧
      Frame (M := real) {3,8,9,10,11,13,15} (Set.Ico u (u+m*k)) s t := by
  apply zeroScatter_spec cur len ptr.one room
  intro d regs before zeros
  have live : Pointers d p q u m n k :=
    ⟨⟨(regs 1 (by decide)).trans ptr.one,(regs 2 (by decide)).trans ptr.len⟩,
      (regs 4 (by decide)).trans ptr.out,(regs 5 (by decide)).trans ptr.left,
      (regs 6 (by decide)).trans ptr.right,(regs 12 (by decide)).trans ptr.width,
      (regs 17 (by decide)).trans ptr.cols⟩
  exact accumulate (A := A) (B := B) live (fun i => (before _ (by omega)).trans (left i))
    (fun i => (before _ (by omega)).trans (right i)) zeros hm hp hq hn hk room fit

end
end MatrixAlgorithms.Dense

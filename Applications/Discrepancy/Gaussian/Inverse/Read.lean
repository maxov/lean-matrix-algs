import Applications.Discrepancy.Gaussian.Inverse.Fill

/-! Each component is the left half of n consecutive rows. The
source address adds one skipped half-row for each preceding row. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Double
open Matrix MatrixAlgorithms.Dense
open MatrixDiscrepancy.RationalProjector.RowSelect.RAM (High invertGram invert_spec)
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n w p q b r : ℕ} {s a t : X} {A : Table n} {x : G}

def offset (z : Fin (n*n)) := z.val+n*z.divNat.val

structure Half (s : X) (w p : ℕ) (v : Fin (n*n) → ℚ) : Prop where
  fit : p+(n+n)*n < 2^w
  cell : ∀ i, s.mem (p+offset i) = .inr (v i)

theorem offset_lt_half (z : Fin (n*n)) : offset z < (n+n)*n := by
  have h := Nat.mul_le_mul_left n z.divNat.isLt.le
  unfold offset
  rw [add_mul]
  omega

theorem halves (h : ArrayAt s w p (flat (doubled A))) :
    Half s w p (flat (A.map Prod.fst)) ∧
    Half s w (p+(n+n)*n) (flat (A.map Prod.snd)) := by
  have fit := h.fit
  rw [mul_add] at fit
  have eq (z : Fin (n*n)) : z.modNat.val+(n+n)*z.divNat.val = offset z := by
    change z.val % n+(n+n)*(z.val/n) = z.val+n*(z.val/n)
    rw [add_mul,← add_assoc,Nat.mod_add_div]
  refine ⟨⟨by omega,fun z => ?_⟩,by omega,fun z => ?_⟩
  · have read := h.cell (finProdFinEquiv (z.divNat.castAdd n,z.modNat.castAdd n))
    rw [flat_apply,left_re] at read
    rw [← eq z]; exact read
  · have read := h.cell (finProdFinEquiv (Fin.natAdd n z.divNat,z.modNat.castAdd n))
    rw [flat_apply,left_im] at read
    change s.mem (p+(z.modNat.val+(n+n)*(n+z.divNat.val))) = _ at read
    rw [← eq z,show p+(n+n)*n+(z.modNat.val+(n+n)*z.divNat.val) =
      p+(z.modNat.val+(n+n)*(n+z.divNat.val)) by ring]
    exact read

def read (src : Fin 48) : Prog :=
  .seq (.op (.alu .wordDiv 9 ![3,24])) <| .seq (.op (.alu .wordMul 9 ![24,9])) <|
  .seq (.op (.alu .wordAdd 9 ![3,9])) (loadAt 8 17 src 9)

theorem read_spec {src : Fin 48} {v : Fin (n*n) → ℚ} (safe : 24 ≤ src)
    (h : Half s w p v) (z : Fin (n*n)) (idx : s.regs 3 = .inl z.val)
    (base : s.regs src = .inl p) (dim : s.regs 24 = .inl n) :
    ∃ t, Exec w (read src) s t 5 ∧ t.regs 8 = .inr (v z) ∧ Frame {8,9,17} ∅ s t := by
  have room := h.fit
  have lt := offset_lt_half z
  unfold offset at lt
  have fit : n < 2^w := by rw [add_mul] at room; have := Nat.le_mul_self n; omega
  have pos := Nat.zero_lt_of_lt z.divNat.isLt
  have small : z.val < 2^w := by omega
  have a : ∃ t, Exec w (read src) s t 5 ∧ t.regs 8 = .inr (v z) :=
    ⟨_,thenDo 4 (exec_wordDiv idx dim small fit pos) <|
      thenDo 3 (exec_wordMul (i := n) (j := z.divNat.val) (by exact dim) rfl fit
        (z.divNat.isLt.trans fit) (by omega)) <|
      thenDo 2 (exec_wordAdd (u := z.val) (v := n*z.divNat.val) (by exact idx) rfl (by omega))
        (exec_loadFieldAt (a := p) (i := offset z)
          (by simp [Data.set,show src ≠ 9 by omega,base]) rfl (by unfold offset; omega)
          (h.cell z)),rfl⟩
  obtain ⟨_,run,out⟩ := a
  exact ⟨_,run,out,Frame.scratch run.within _ (by simp [read,loadAt,Frame.destination])⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Double

import MatrixAlgorithms.Vector

/-! A read-only inner product used both independently and as the inner loop of a dense
matrix-vector product. The accumulator starts at zero even for length zero. -/
namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic
noncomputable section

def dotStep : Block :=
  .seq pair <| .seq (.op (.alu .mul 8 ![8,9])) <|
  .seq (.op (.alu .add 11 ![11,8])) (.op (.alu .wordAdd 3 ![3,1]))

def dot : Block :=
  .seq (.op (.const 3 (.word 0))) <| .seq (.op (.const 11 (.rational 0))) <|
  .loop (belowLength 3 2) dotStep

variable {n w p q : ℕ} {s : D} {x y : Vec n}

private def partialDot (x y : Vec n) (i : ℕ) :=
  ∑ j ∈ Finset.range i, if h : j < n then x ⟨j,h⟩ * y ⟨j,h⟩ else 0

private structure Inv (s : D) (x y : Vec n) (i : ℕ) (d : D) : Prop where
  keep : Keep s d
  idx : d.regs 3 = .inl i
  acc : d.regs 11 = .inr (partialDot x y i)
  mem : d.mem = s.mem

theorem dot_spec (head : Bounds s n) (left : s.regs 4 = .inl p) (right : s.regs 5 = .inl q)
    (fit : n < 2^w) (hp : p+n ≤ 2^w) (hq : q+n ≤ 2^w)
    (hx : Holds s p x) (hy : Holds s q y) :
    ∃ t, ExecWithin w dot s t (1 + (1 + (n * 9 + 2))) ∧
      t.regs 11 = .inr (dotProduct x y) ∧ Keep s t ∧ t.mem = s.mem := by
  let d₀ := (s.set 3 (.inl 0)).set 11 (.inr 0)
  have start : Inv s x y 0 d₀ := by
    refine ⟨?_, rfl, ?_, rfl⟩
    · intro l hl
      obtain ⟨h3, _, _, _, h11⟩ := protected_ne hl
      simp [d₀, Data.set, h3, h11]
    · simp [d₀, Data.set, partialDot]
  have next (i : ℕ) (d : D) (h : Inv s x y i d) (hi : i < n) :
      ∃ t, ExecWithin w dotStep d t 7 ∧ Inv s x y (i+1) t := by
    let j : Fin n := ⟨i,hi⟩
    have read := pair_spec ((h.keep 4 (by decide)).trans left) ((h.keep 5 (by decide)).trans right)
      h.idx (by omega : p+i < 2^w) (by omega)
      (by rw [h.mem]; exact hx j : d.mem (p+i) = .inr (x j))
      (by rw [h.mem]; exact hy j : d.mem (q+i) = .inr (y j))
    have one := (h.keep 1 (by decide)).trans head.one
    refine ⟨_, (read.seq ((exec_mul (dst := 8) (a := 8) (b := 9) (x := x j) (y := y j) rfl rfl).seq
      ((exec_add (dst := 11) (a := 11) (b := 8) (x := partialDot x y i)
        (y := x j * y j) (by exact h.acc) rfl).seq
        (exec_wordAdd (dst := 3) (a := 3) (b := 1) (u := i) (v := 1)
          (by exact h.idx) (by exact one) (by omega))))).within, ?_, rfl, ?_, h.mem⟩
    · intro l hl
      obtain ⟨h3, h8, h9, h10, h11⟩ := protected_ne hl
      simp [loaded, Data.set, h3, h8, h9, h10, h11, h.keep l hl]
    · have sum : partialDot x y (i+1) = partialDot x y i + x j * y j := by
        simp [partialDot, Finset.sum_range_succ, hi, j]
      rw [sum]
      rfl
  obtain ⟨t, loop, h⟩ := scan 3 2 fit (Inv s x y)
    (fun _ _ d => ⟨d.idx, (d.keep 2 (by decide)).trans head.len⟩) start next
  have init := exec_word (s := s) (dst := 3) (Nat.two_pow_pos w)
  refine ⟨t, init.within.seq (exec_zero.within.seq loop), ?_, h.keep, h.mem⟩
  rw [h.acc]
  simp [dotProduct, partialDot, ← Fin.sum_univ_eq_sum_range]

end
end MatrixAlgorithms.Kernel

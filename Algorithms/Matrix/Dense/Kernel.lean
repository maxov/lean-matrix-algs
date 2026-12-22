import Algorithms.Matrix.Vector.Dot

/-! A rectangular matrix-vector product. The inner loop is the same read-only dot product
used for vectors. Each row has a length header, so consecutive row bases differ by n + 1.
Register 12 holds the row count and 13 the row index. -/
namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {m n w p q u : ℕ} {s : D} {x : Vec n} {A : Matrix (Fin m) (Fin n) ℝ}

def Rows (s : D) (p : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) :=
  ∀ j : Fin m, Holds s (p + j.val * (n+1)) (A j)

abbrev Stable (l : Reg) := Protected l ∧ l ≠ 4 ∧ l ≠ 13

def Saved (s t : D) := ∀ l, Stable l → t.regs l = s.regs l

def advance : Block :=
  .seq (.op (.alu .wordAdd 4 ![4,2])) <| .seq (.op (.alu .wordAdd 4 ![4,1]))
    (.op (.alu .wordAdd 13 ![13,1]))

def row : Block := .seq dot (.seq (storeAt 11 10 6 13) advance)

def mv : Block := .seq (.op (.const 13 (.word 0))) (.loop (belowLength 13 12) row)

private structure Loop (s : D) (p u : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (x : Vec n)
    (i : ℕ) (d : D) : Prop where
  keep : Saved s d
  idx : d.regs 13 = .inl i
  base : d.regs 4 = .inl (p + i * (n+1))
  done : ∀ j : Fin m, j.val < i → d.mem (u+j.val) = .inr (A.mulVec x j)
  rest : Outside s d u i

/-- The result goes to a separate range after both operands. The proof allows arbitrary
old values in that range. The final row increment also has to fit at width w. -/
theorem mv_spec (head : Bounds s n) (nr : s.regs 12 = .inl m) (left : s.regs 4 = .inl p)
    (right : s.regs 5 = .inl q) (out : s.regs 6 = .inl u)
    (ha : p+m*(n+1) ≤ u) (hx : q+n ≤ u) (room : u+m < 2^w)
    (matrix : Rows s p A) (vec : Holds s q x) :
    ∃ t, ExecWithin w mv s t (1 + (m * (9*n+11) + 2)) ∧
      Writes w mv s u m ∧
      Holds t u (A.mulVec x) ∧ Saved s t ∧ Outside s t u m := by
  have first : Loop s p u A x 0 (s.set 13 (.inl 0)) := by
    refine ⟨fun l hl => Function.update_of_ne hl.2.2 _ _, rfl, ?_,
      fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ _ => rfl⟩
    simpa [Data.set, Function.update] using left
  have step (i : ℕ) (d : D) (h : Loop s p u A x i d) (hi : i < m) :
      ∃ t, ExecWithin w row d t (9*n+9) ∧ Writes w row d u m ∧ Loop s p u A x (i+1) t := by
    let j : Fin m := ⟨i, hi⟩
    let a := p + i * (n+1)
    have hr : a+n+1 ≤ u := by
      have hmul := Nat.mul_le_mul_right (n+1) hi
      rw [Nat.succ_mul] at hmul
      unfold a
      omega
    have line : Holds d a (A j) := by
      intro k
      exact (h.rest _ (by omega)).trans (matrix j k)
    have data : Holds d q x := fun k => (h.rest _ (by omega)).trans (vec k)
    have bounds : Bounds d n := ⟨(h.keep 1 (by decide)).trans head.one,
      (h.keep 2 (by decide)).trans head.len⟩
    obtain ⟨e, run, acc, keep, mem⟩ := dot_spec bounds h.base
      ((h.keep 5 (by decide)).trans right) (by omega : n < 2^w) (by unfold a at hr; omega)
      (by omega) line data
    have saved : Saved s e := fun l hl => (keep l hl.1).trans (h.keep l hl)
    have idx := (keep 13 (by decide)).trans h.idx
    have base : e.regs 4 = .inl a := (keep 4 (by decide)).trans h.base
    have one := (saved 1 (by decide)).trans head.one
    have len := (saved 2 (by decide)).trans head.len
    have wr := exec_storeFieldAt (tmp := 10) ((saved 6 (by decide)).trans out) idx
      (by omega : u+i < 2^w) (by decide) acc
    let f := (e.set 10 (.inl (u+i))).write (u+i) (.inr (A.mulVec x j))
    have move : Exec w advance f
        (((f.set 4 (.inl (a+n))).set 4 (.inl (a+n+1))).set 13 (.inl (i+1))) 3 :=
      (exec_wordAdd (x := f) (dst := 4) (a := 4) (b := 2) (u := a) (v := n)
        (by exact base) (by exact len) (by omega : a+n < 2^w)).seq
        ((exec_wordAdd (dst := 4) (a := 4) (b := 1) (u := a+n) (v := 1)
          rfl (by exact one) (by omega)).seq
          (exec_wordAdd (dst := 13) (a := 13) (b := 1) (u := i) (v := 1)
            (by exact idx) (by exact one) (by omega)))
    refine ⟨_, (run.seq (wr.seq move).within).mono (by omega), ?_, ?_, rfl, ?_, ?_, ?_⟩
    · exact AtOps.seq run (WritesIn.read rfl) (AtOps.seq wr.within
        (writesAt ((saved 6 (by decide)).trans out) idx (by omega) (by simp [hi]))
        (WritesIn.read rfl))
    · intro l hl
      have h10 := (protected_ne hl.1).2.2.2.1
      simp [Data.set, Data.write, f, hl.2.1, hl.2.2, h10, saved l hl]
    · rw [show p+(i+1)*(n+1) = a+n+1 by unfold a; rw [Nat.succ_mul]; omega]
      rfl
    · intro k hk
      by_cases eq : k = j
      · subst k
        simp [Data.set, Data.write, f, j]
      have ne : k.val ≠ i := fun e => eq (Fin.ext e)
      simp [Data.set, Data.write, f, Function.update_of_ne (by omega : u+k.val ≠ u+i),
        mem, h.done k (by omega)]
    · intro l hl
      simp [Data.set, Data.write, f, Function.update_of_ne (by omega : l ≠ u+i),
        mem, h.rest l (by omega)]
  obtain ⟨t, run, safe, h⟩ := scanWithWrites 13 12 (by omega : m < 2^w) (Loop s p u A x)
    (fun _ _ d => ⟨d.idx, (d.keep 12 (by decide)).trans nr⟩) first step
  exact ⟨t, (exec_word (s := s) (dst := 13) (Nat.two_pow_pos w)).within.seq run,
    AtOps.seq (exec_word (s := s) (dst := 13) (Nat.two_pow_pos w)).within (WritesIn.read rfl) safe,
    fun j => h.done j j.isLt, h.keep, h.rest⟩

end
end MatrixAlgorithms.Kernel

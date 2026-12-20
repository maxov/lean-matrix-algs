import MatrixAlgorithms.Update

/-! Scatter-add on a contiguous vector. Each iteration computes its destination
and contribution once, then reads the current cell before adding. Repeated
indices are allowed. -/

namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic
noncomputable section

variable {n m w p b : ℕ} {s : D} (index : Fin m → Fin n) (v : Vec m) (x : Vec n)

def scattered : Vec n := fun j => x j + ∑ i, if j = index i then v i else 0

private def partialSum (i : ℕ) : Vec n := fun j =>
  x j + ∑ k : Fin m, if k.val < i ∧ j = index k then v k else 0

private theorem partial_next (i : Fin m) (j : Fin n) :
    partialSum index v x (i.val+1) j =
      partialSum index v x i.val j + (if j = index i then v i else 0) := by
  unfold partialSum
  rw [add_assoc, ← Fintype.sum_ite_eq i (fun k => if j = index k then v k else 0),
    ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases eq : i = k
  · subst k; simp
  have : k.val ≠ i.val := fun e => eq (Fin.ext e.symm)
  simp [eq, show k.val < i.val + 1 ↔ k.val < i.val by omega]

def scatter (element : Block) : Block :=
  .seq (.op (.const 3 (.word 0))) <| .loop (belowLength 3 2) <| .seq element <|
  .seq (.op (.alu .wordAdd 10 ![4,9])) <| .seq (.op (.load 9 10)) <|
  .seq (.op (.alu .add 8 ![9,8])) <| .seq (.op (.store 10 8)) (.op (.alu .wordAdd 3 ![3,1]))

/-- The element reads any data guaranteed available after previous writes.
Register 9 receives the destination index and 8 the field contribution. -/
theorem scatter_spec {element : Block} (header : Bounds s m) (base : s.regs 4 = .inl p)
    (fit : m < 2^w) (room : p+n ≤ 2^w) (init : Holds s p x)
    (eval : ∀ (j : Fin m) d, Keep s d → Outside s d p n → d.regs 3 = .inl j.val →
      ∃ e, ExecWithin w element d e b ∧ e.regs 9 = .inl (index j).val ∧
        e.regs 8 = .inr (v j) ∧ e.regs 3 = .inl j.val ∧ Keep d e ∧ e.mem = d.mem) :
    ∃ t, ExecWithin w (scatter element) s t (1 + (m*(b+7)+2)) ∧
      Holds t p (scattered index v x) ∧ Keep s t ∧ Outside s t p n := by
  let I (i : ℕ) (d : D) := d.regs 3 = .inl i ∧ Holds d p (partialSum index v x i) ∧
    Keep s d ∧ Outside s d p n
  have start : I 0 (s.set 3 (.inl 0)) := by
    refine ⟨rfl, ?_, fun j hj => Function.update_of_ne hj.1 _ _, fun _ _ => rfl⟩
    intro j
    simpa [partialSum, Data.set] using init j
  let body : Block := .seq element <|
    .seq (.op (.alu .wordAdd 10 ![4,9])) <| .seq (.op (.load 9 10)) <|
    .seq (.op (.alu .add 8 ![9,8])) <| .seq (.op (.store 10 8)) (.op (.alu .wordAdd 3 ![3,1]))
  have step (i : ℕ) (d : D) (h : I i d) (hi : i < m) :
      ∃ t, ExecWithin w body d t (b+5) ∧ I (i+1) t := by
    let j : Fin m := ⟨i, hi⟩
    obtain ⟨idx, data, keep, rest⟩ := h
    obtain ⟨e, run, dst, val, counter, preserved, mem⟩ := eval j d keep rest idx
    have k := keep.trans preserved
    let a := p + (index j).val
    let y := partialSum index v x i (index j)
    have ha : a < 2^w := by unfold a; omega
    have addr := exec_wordAdd (dst := 10) ((k 4 (by decide)).trans base) dst ha
    have read := exec_read (s := e.set 10 (.inl a)) (addr := 10) (dst := 9) (v := .inr y)
      rfl ((congrFun mem a).trans (data (index j))) ha rfl
    let f := (e.set 10 (.inl a)).set 9 (.inr y)
    have add := exec_add (s := f) (dst := 8) (a := 9) (b := 8) (x := y) (y := v j) (w := w)
      rfl (by exact val)
    let g := f.set 8 (.inr (y + v j))
    have store := Exec.store (x := g) (k := w) (addr := 10) (src := 8) (a := a)
      (by change address w (.inl a : ℕ ⊕ ℝ) = some a; simp [address, ha]) rfl
    let u := g.write a (.inr (y + v j))
    have inc := exec_wordAdd (x := u) (dst := 3) (a := 3) (b := 1) (u := i) (v := 1)
      (by exact counter) (by exact (k 1 (by decide)).trans header.one) (by omega : i+1 < 2^w)
    refine ⟨u.set 3 (.inl (i+1)), run.seq (addr.seq (read.seq (add.seq (store.seq inc)))).within,
      rfl, ?_, ?_, ?_⟩
    · intro l
      rw [partial_next index v x j]
      by_cases eq : l = index j
      · subst l; simp [u, Data.set, Data.write, a, y, j]
      · have ne : p + l.val ≠ a := fun h => eq (Fin.ext (Nat.add_left_cancel h))
        simp [u, g, f, Data.set, Data.write, Function.update_of_ne ne, mem, data l, eq, j]
    · intro l hl
      obtain ⟨h3,h8,h9,h10,_⟩ := protected_ne hl
      simp [u, g, f, Data.set, Data.write, h3, h8, h9, h10, k l hl]
    · intro l hl
      have ne : l ≠ a := by unfold a; omega
      simp [u, g, f, Data.set, Data.write, Function.update_of_ne ne, mem, rest l hl]
  obtain ⟨t, loop, _, data, keep, rest⟩ := scan 3 2 fit I
    (fun _ _ h => ⟨h.1, (h.2.2.1 2 (by decide)).trans header.len⟩) start step
  refine ⟨t, (exec_word (s := s) (dst := 3) (Nat.two_pow_pos w)).within.seq loop, ?_, keep, rest⟩
  intro j
  simpa [partialSum, scattered, Fin.isLt] using data j

end
end MatrixAlgorithms.Kernel

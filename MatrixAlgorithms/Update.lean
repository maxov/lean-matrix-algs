import MatrixAlgorithms.Basic

/-! In-place vector updates. Registers 0, 1 and 2 hold zero, one and the length.
Register 3 is the counter. Register 4 points to the output, and the element block
produces its result in 8. The surrounding computation can use 12 and above. -/
namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

abbrev Protected (j : Reg) := j ≠ 3 ∧ (j.val < 8 ∨ 12 ≤ j.val)

def Keep (s t : D) := ∀ j, Protected j → t.regs j = s.regs j

def Outside (s t : D) (p n : ℕ) :=
  ∀ a, a < p ∨ p + n ≤ a → t.mem a = s.mem a

/-- Every store, including a temporary one, must land in this interval. -/
abbrev Writes (w : ℕ) (c : Block) (s : D) (p n : ℕ) :=
  WritesIn (M := real) w c s (Set.Ico p (p+n))

structure Bounds (s : D) (n : ℕ) : Prop where
  one : s.regs 1 = .inl 1
  len : s.regs 2 = .inl n

theorem Keep.trans {s t u : D} (h : Keep s t) (g : Keep t u) : Keep s u :=
  fun j hj => (g j hj).trans (h j hj)

theorem protected_ne {j : Reg} (h : Protected j) :
    j ≠ 3 ∧ j ≠ 8 ∧ j ≠ 9 ∧ j ≠ 10 ∧ j ≠ 11 := by
  refine ⟨h.1, ?_, ?_, ?_, ?_⟩
  all_goals rintro rfl; revert h; decide

variable {n w p b : ℕ} {s : D} {z : Fin n → ℕ ⊕ ℝ}

/-- After i stores, the completed prefix is correct and cells outside it are untouched. -/
structure Prefix (s : D) (p : ℕ) (z : Fin n → ℕ ⊕ ℝ) (i : ℕ) (d : D) : Prop where
  keep : Keep s d
  idx : d.regs 3 = .inl i
  written : ∀ j : Fin n, j.val < i → d.mem (p + j.val) = z j
  rest : Outside s d p i

def update (element : Block) : Block :=
  .seq (.op (.const 3 (.word 0))) <|
  .loop (belowLength 3 2) <|
  .seq element (.seq (storeAt 8 10 4 3) (.op (.alu .wordAdd 3 ![3,1])))

/-- An element block may read the current cell, even when it doubles as its own output.
Its cost includes all computations needed to produce the new value. -/
theorem updateCells_spec {element : Block} (valid : ∀ j, admissible w (z j) = true)
    (header : Bounds s n) (base : s.regs 4 = .inl p)
    (fit : n < 2 ^ w) (room : p + n ≤ 2 ^ w)
    (pure : readOnly element) (eval : ∀ (j : Fin n) d, Prefix s p z j.val d →
      ∃ e, Exec w element d e b ∧ e.regs 8 = z j ∧ e.regs 3 = .inl j.val ∧
        Keep d e ∧ e.mem = d.mem) :
    ∃ t, Exec w (update element) s t (1 + (n * (b + 3 + 2) + 2)) ∧
      Writes w (update element) s p n ∧ (∀ j : Fin n, t.mem (p+j.val) = z j) ∧ Keep s t ∧ Outside s t p n := by
  have start : Prefix s p z 0 (s.set 3 (.inl 0)) := by
    refine ⟨fun j hj => Function.update_of_ne hj.1 _ _, by simp [Data.set], ?_, fun _ _ => rfl⟩
    exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  let step : Block := .seq element (.seq (storeAt 8 10 4 3) (.op (.alu .wordAdd 3 ![3,1])))
  have next (i : ℕ) (d : D) (h : Prefix s p z i d) (hi : i < n) :
      ∃ t, Exec w step d t (b + 3) ∧ Writes w step d p n ∧ Prefix s p z (i+1) t := by
    let j : Fin n := ⟨i, hi⟩
    obtain ⟨e, run, val, idx, keep, mem⟩ := eval j d h
    have k := h.keep.trans keep
    have hp : e.regs 4 = .inl p := (k 4 (by decide)).trans base
    have one : e.regs 1 = .inl 1 := (k 1 (by decide)).trans header.one
    have store := exec_storeAt (src := 8) (tmp := 10) hp idx (by change p+i < 2^w; omega)
      (by decide) (by rw [val]; exact valid j)
    rw [val] at store
    let u := (e.set 10 (.inl (p+i))).write (p+i) (z j)
    have inc := exec_wordAdd (x := u) (dst := 3) (a := 3) (b := 1) (u := i) (v := 1)
      (by exact idx) (by exact one) (by omega : i+1 < 2^w)
    refine ⟨_, run.seq (store.seq inc), ?_, ?_, ?_, ?_, ?_⟩
    · exact AtOps.seq run.within (WritesIn.read pure)
        (AtOps.seq store.within (writesAt hp idx (by change p+i < 2^w; omega)
          (by simp [j,hi])) (WritesIn.read rfl))
    · intro l hl
      obtain ⟨h3, _, _, h10, _⟩ := protected_ne hl
      simp [u, Data.set, Data.write, h3, h10, k l hl]
    · simp [Data.set]
    · intro l hl
      by_cases eq : l = j
      · subst l
        simp [u, Data.set, Data.write, j]
      have ne : l.val ≠ i := fun e => eq (Fin.ext e)
      simp [u, Data.set, Data.write, Function.update_of_ne (by omega : p+l.val ≠ p+i),
        mem, h.written l (by omega)]
    · intro a ha
      simp [u, Data.set, Data.write, Function.update_of_ne (by omega : a ≠ p+i),
        mem, h.rest a (by omega)]
  have bounds (i : ℕ) (d : D) (h : Prefix s p z i d) :=
    And.intro h.idx ((h.keep 2 (by decide)).trans header.len)
  obtain ⟨t, loop, done⟩ := scanExact (body := step) (b := b+3) 3 2 fit (Prefix s p z)
    bounds start (fun i d h hi => let ⟨t,r,_,inv⟩ := next i d h hi; ⟨t,r,inv⟩)
  have writes := writesScan (body := step) (b := b+3) (W := Set.Ico p (p+n)) 3 2 fit
    (Prefix s p z) bounds start (fun i d h hi =>
      let ⟨t,r,h',inv⟩ := next i d h hi; ⟨t,r.within,h',inv⟩)
  exact ⟨t, (exec_word (s := s) (dst := 3) (Nat.two_pow_pos w)).seq loop,
    AtOps.seq (exec_word (s := s) (dst := 3) (Nat.two_pow_pos w)).within (WritesIn.read rfl) writes,
    fun j => done.written j j.isLt, done.keep, done.rest⟩

/-- Field entries are admissible at every width. -/
theorem update_spec {element : Block} {v : Vec n}
    (header : Bounds s n) (base : s.regs 4 = .inl p)
    (fit : n < 2 ^ w) (room : p + n ≤ 2 ^ w)
    (pure : readOnly element) (eval : ∀ (j : Fin n) d, Prefix s p (fun i => .inr (v i)) j.val d →
      ∃ e, Exec w element d e b ∧ e.regs 8 = .inr (v j) ∧ e.regs 3 = .inl j.val ∧
        Keep d e ∧ e.mem = d.mem) :
    ∃ t, Exec w (update element) s t (1 + (n * (b + 3 + 2) + 2)) ∧
      Writes w (update element) s p n ∧ Holds t p v ∧ Keep s t ∧ Outside s t p n :=
  updateCells_spec (z := fun i => .inr (v i)) (fun _ => rfl) header base fit room pure eval

end
end MatrixAlgorithms.Kernel

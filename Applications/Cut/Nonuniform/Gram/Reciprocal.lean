import Applications.Cut.Nonuniform.Gram.Column

/-! Zero pivots have reciprocal zero in the mathematical program. Guarded
division produces that value without executing a division by zero. -/
namespace SC.GramRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n m w i p j k t l : ℕ} {s a b : Scores.State} {A : Fin n → Fin n → ℚ}
    {x : Fin n} {q : ℚ} {v : Fin n → ℚ}

def reciprocal : Block :=
  .seq (loadAt 11 11 6 3) <| .seq (.op (.const 12 (.rational 1))) <|
    .seq (checkedDiv 12 11 10) (.op (.copy 13 7))

theorem reciprocal_spec (h : Header s n x.val)
    (col : ArrayAt s w (column n) (fun y => A y x)) :
    ∃ a, Exec w reciprocal s a 8 ∧ a.regs 12 = .inr (coeff A x) ∧
      a.regs 13 = .inl (scratch n) ∧ Frame {10,11,12,13} ∅ s a := by
  have read := exec_loadFieldAt (dst := 11) (tmp := 11) h.col h.idx
    ((Nat.add_lt_add_left x.isLt _).trans col.fit) (col.cell x)
  let b := ((s.set 11 (.inl (column n+x.val))).set 11 (.inr (A x x))).set 12 (.inr 1)
  obtain ⟨c,div,val,_,fr⟩ := checkedDiv_spec (s := b) (a := 12) (b := 11)
    (flag := 10) (x := (1 : ℚ)) (y := A x x) w rfl rfl (by decide) (by decide)
  have init := exec_copy (dst := 13) ((fr.reg 7 (by decide)).trans h.buf) col.fit
  have run : Exec w reciprocal s (c.set 13 (.inl (scratch n))) 8 :=
    read.seq (exec_one.seq (div.seq init))
  rw [one_div] at val
  exact ⟨_,run,val,rfl,Frame.scratch run.within _ (by decide)⟩

def extract : Block := .seq reciprocal Digits.digits

theorem extract_spec (h : Header s n x.val)
    (col : ArrayAt s w (column n) (fun y => A y x)) (depth : Digits.depth (coeff A x) ≤ k)
    (room : floorPtr n k < 2^w) :
    ∃ a, ExecWithin w extract s a (8+price k) ∧ a.regs 12 = .inr (coeff A x) ∧
      a.regs 13 = .inl (scratch n+(vec (coeff A x)).1) ∧
      ArrayAt a w (scratch n) (vec (coeff A x)).2 ∧
      UnchangedOutside s a (scratch n) (vec (coeff A x)).1 := by
  have fit : scratch n+(vec (coeff A x)).1 < 2^w := by
    unfold floorPtr at room
    have := length_le _ depth
    omega
  obtain ⟨b,start,q,ptr,f⟩ := reciprocal_spec h col
  obtain ⟨a,run,out⟩ := Digits.digits_spec ptr ((f.reg 1 (by decide)).trans h.one) q
    (by simpa [Digits.values,vec] using fit)
  refine ⟨a,start.within.seq (run.mono (cost_le _ depth)),(Frame.saved run 12 (by decide)).trans q,
    by simpa [Digits.values,vec] using out.ptr,⟨fit,?_⟩,?_⟩
  · intro u
    simpa [Digits.values,vec] using out.cell u.val (by simp [Digits.values])
  · intro i hi
    exact (out.other i (by simpa [Digits.values,vec] using hi)).trans (congrFun f.mem_eq i)

end SC.GramRAM

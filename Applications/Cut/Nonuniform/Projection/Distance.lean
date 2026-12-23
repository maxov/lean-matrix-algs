import Applications.Cut.Nonuniform.Projection.Sign

/-! The same summation with two column reads computes the squared
distance for each ordered pair, without any metric hypothesis. -/
namespace SC.Project
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n m w p q r i t : ℕ} {s a b : Scores.State} {v : Fin n → Fin m → ℚ}
    {e : Fin m → Bool} {x y : Fin n}

def square : Block :=
  .seq (.op (.alu .wordMul 22 ![2,19])) <| .seq (.op (.alu .wordDiv 20 ![15,2])) <|
  .seq (.op (.alu .wordMod 21 ![15,2])) <| .seq (.op (.alu .wordAdd 20 ![20,22])) <|
  .seq (.op (.alu .wordAdd 21 ![21,22])) <| .seq (loadAt 20 20 4 20) <|
  .seq (loadAt 21 21 4 21) <| .seq (.op (.alu .sub 20 ![20,21]))
    (.op (.alu .mul 20 ![20,20]))

theorem square_spec (u : Fin m) (j : Fin (n*n)) (h : InputAt s w p v)
    (row : s.regs 15 = .inl j.val) (idx : s.regs 19 = .inl u.val) (fj : j.val < 2^w) :
    ∃ a, Exec w square s a 11 ∧ a.regs 20 = .inr ((v j.divNat u - v j.modNat u)^2) ∧
      Frame Temp ∅ s a := by
  let x := j.divNat
  let y := j.modNat
  have hx := offset_lt u x
  have hy := offset_lt u y
  have fit := h.mat.fit
  have pos := Nat.zero_lt_of_lt x.isLt
  have aux : ∃ a, Exec w square s a 11 ∧ a.regs 20 = .inr ((v x u-v y u)*(v x u-v y u)) :=
    ⟨_,thenDo 10 (exec_wordMul h.dim idx h.fn (u.isLt.trans h.fm) (by omega)) <|
      thenDo 9 (exec_wordDiv (i := j.val) (j := n) (by exact row) (by exact h.dim) fj h.fn pos) <|
      thenDo 8 (exec_wordMod (i := j.val) (j := n) (by exact row) (by exact h.dim) fj h.fn pos) <|
      thenDo 7 (exec_wordAdd (u := x.val) (v := n*u.val) rfl rfl (by omega)) <|
      thenDo 6 (exec_wordAdd (u := y.val) (v := n*u.val) rfl rfl (by omega)) <|
      thenDo 4 (exec_loadFieldAt (a := p) (i := x.val+n*u.val) (by exact h.src) rfl
        (by omega) (by exact h.cell u x)) <|
      thenDo 2 (exec_loadFieldAt (a := p) (i := y.val+n*u.val) (by exact h.src) rfl
        (by omega) (by exact h.cell u y)) <|
      thenDo 1 (exec_sub (x := v x u) (y := v y u) rfl rfl)
        (exec_mul (x := v x u-v y u) (y := v x u-v y u) rfl rfl),rfl⟩
  obtain ⟨a,run,out⟩ := aux
  rw [sq]
  exact ⟨a,run,out,Frame.scratch run.within _ (by decide)⟩

theorem distance_spec (h : InputAt s w p v) (j : Fin (n*n)) (idx : s.regs 15 = .inl j.val)
    (fj : j.val < 2^w) :
    ∃ a, Exec w (total square) s a (1+(1+(m*(11+2+2)+2))) ∧
      a.regs 18 = .inr (distances v j.divNat j.modNat) ∧ Frame Work ∅ s a :=
  total_spec (fun u => (v j.divNat u-v j.modNat u)^2) h.one h.len h.fm fun u _ f i =>
    square_spec u j (h.keep f) ((f.reg 15 (by decide)).trans idx) i fj

end SC.Project

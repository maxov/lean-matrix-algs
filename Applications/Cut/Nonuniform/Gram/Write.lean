import Applications.Cut.Nonuniform.Gram.Pivot

/-! Form the column-major outer product of the saved column and the
rational square vector. Its first column gets the lowest available address. -/
namespace SC.GramRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n m w i p j k t l : ℕ} {s a b : Scores.State} {A : Fin n → Fin n → ℚ}
    {x : Fin n} {q : ℚ} {v : Fin n → ℚ}

def productCell (src : Fin 28) : Block :=
  .seq (.op (.alu .wordMod 18 ![15,2])) <| .seq (loadAt 18 18 6 18) <|
  .seq (.op (.alu .wordDiv 19 ![15,2])) <| .seq (loadAt 19 19 src 19)
    (.op (.alu .mul 18 ![18,19]))

theorem product_spec {src : Fin 28} {z : Fin m → ℚ} (u : Fin (m*n))
    (safe : src ≠ 18 ∧ src ≠ 19) (h : Header a n i) (base : a.regs src = .inl j)
    (col : ArrayAt a w (column n) v) (digits : ArrayAt a w j z)
    (idx : a.regs 15 = .inl u.val) (hu : u.val < 2^w) :
    ∃ b, Exec w (productCell src) a b 7 ∧ b.regs 18 = .inr (v u.modNat*z u.divNat) ∧
      Frame {18,19} ∅ a b := by
  let y := u.modNat
  let r := u.divNat
  have hn : n < 2^w := by have := col.fit; omega
  have pos := Nat.zero_lt_of_lt y.isLt
  have cf := (Nat.add_lt_add_left y.isLt _).trans col.fit
  have df := (Nat.add_lt_add_left r.isLt _).trans digits.fit
  have aux : ∃ b, Exec w (productCell src) a b 7 ∧ b.regs 18 = .inr (v y*z r) :=
    ⟨_,thenDo 6 (exec_wordMod idx h.dim hu hn pos) <|
      thenDo 4 (exec_loadFieldAt (a := column n) (i := y.val) (by exact h.col) rfl cf
        (by exact col.cell y)) <|
      thenDo 3 (exec_wordDiv (i := u.val) (j := n) (by exact idx) (by exact h.dim) hu hn pos) <|
      thenDo 1 (exec_loadFieldAt (a := j) (i := r.val) (by simp [Data.set,safe.1,safe.2,base]) rfl df
        (by exact digits.cell r))
      (exec_mul (x := v y) (y := z r) rfl rfl),rfl⟩
  obtain ⟨b,run,val⟩ := aux
  exact ⟨b,run,val,Frame.scratch run.within _ (by simp [productCell,loadAt,Cslib.Program.Code.ops,
    Frame.destination])⟩

def push : Block := (slots 11 8).program (productCell 7)

theorem push_spec (h : Header s n x.val) (ptr : s.regs 8 = .inl p)
    (len : s.regs 11 = .inl ((vec (coeff A x)).1*n))
    (col : ArrayAt s w (column n) (fun y => A y x))
    (digits : ArrayAt s w (scratch n) (vec (coeff A x)).2)
    (space : scratch n+(vec (coeff A x)).1 ≤ p)
    (room : p+(vec (coeff A x)).1*n < 2^w) :
    ∃ a, Exec w push s a (1+((vec (coeff A x)).1*n*(7+3+2)+2)) ∧
      Low s a ∧ UnchangedOutside s a p ((vec (coeff A x)).1*n) ∧ ArrayAt a w p (block A x) := by
  apply table_spec (by decide) h.one len ptr room (by decide)
  intro u a low idx rest
  have hdr := h.low low
  have hu := u.isLt.trans (show (vec (coeff A x)).1*n < 2^w by omega)
  obtain ⟨b,run,val,_⟩ := product_spec (src := 7) u (by decide) hdr hdr.buf
    (UnchangedOutside.array rest col (by unfold scratch at space; omega))
    (UnchangedOutside.array rest digits (by omega)) idx hu
  exact ⟨b,run,val,Frame.scratch run.within _ (by decide)⟩

end SC.GramRAM

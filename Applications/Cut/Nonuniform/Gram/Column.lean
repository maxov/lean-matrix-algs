import Applications.Cut.Nonuniform.Gram.Layout

/-! Save the pivot column before overwriting any residual entries. -/
namespace SC.GramRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n m w i p j k t l : ℕ} {s a b : Scores.State} {A : Fin n → Fin n → ℚ}
    {x : Fin n} {q : ℚ} {v : Fin n → ℚ}

def fetch : Block :=
  .seq (.op (.alu .wordMul 18 ![2,15])) <| .seq (.op (.alu .wordAdd 18 ![3,18]))
    (loadAt 18 18 4 18)

def save : Block := (slots 2 6).program fetch

theorem save_spec (h : Header s n x.val) (data : TableAt s w A) (room : scratch n < 2^w) :
    ∃ a, Exec w save s a (1+(n*(4+3+2)+2)) ∧ Low s a ∧ UnchangedOutside s a (column n) n ∧
      ArrayAt a w (column n) (fun y => A y x) := by
  apply table_spec (by decide) h.one h.dim h.col room (by decide)
  intro u a low idx rest
  have hdr := h.low low
  have hn : n < 2^w := by unfold scratch at room; omega
  have off := offset_lt u x
  have mem := data.cell (finProdFinEquiv (u,x))
  rw [flat_apply] at mem
  have cell : a.mem (3+(x.val+n*u.val)) = .inr (A u x) :=
    (rest _ (Or.inl (by unfold column; omega))).trans mem
  have run : ∃ b, Exec w fetch a b 4 ∧ b.regs 18 = .inr (A u x) := by
    have fit := data.fit
    exact ⟨_,thenDo 3 (exec_wordMul hdr.dim idx hn (u.isLt.trans hn) (by omega)) <|
      thenDo 2 (exec_wordAdd (u := x.val) (v := n*u.val) (by exact hdr.idx) rfl (by omega))
        (exec_loadFieldAt (a := 3) (i := x.val+n*u.val) (by exact hdr.base) rfl (by omega)
          (by exact cell)),rfl⟩
  obtain ⟨b,run,v⟩ := run
  exact ⟨b,run,v,Frame.scratch run.within _ (by decide)⟩

end SC.GramRAM

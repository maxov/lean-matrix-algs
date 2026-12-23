import Applications.Discrepancy.Projection.Matrix.Load

/-! Tabulate the weighted transpose without materializing a diagonal
matrix. The source rows and weight vector precede all scratch space. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM
open MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p b w i j k : ℕ} {J : Matrix (Fin n) (Fin d) ℚ} {u : Fin n}
    {S : Finset (Fin n)} {s t a : X}
    {m q r : ℕ} {M : Matrix (Fin k) (Fin d) ℚ}
    {v : Fin d → ℚ}

def transSlots : Tabulate 48 := ⟨3,2,25,33,8,10,by decide,by decide⟩

def transpose : Prog :=
  .seq (.op (.alu .wordMul 2 ![27,31])) (transSlots.program ratio)

def transCost (k d : ℕ) := 1+(1+(d*k*(12+3+2)+2))

theorem Sources.keep (g : Sources s p q k d) (f : High s t) : Sources t p q k d :=
  ⟨(f 25 (by decide)).trans g.one,(f 27 (by decide)).trans g.cols,
    (f 30 (by decide)).trans g.src,(f 31 (by decide)).trans g.rows,(f 33 (by decide)).trans g.dst⟩

theorem transpose_spec (h : Space w p q k d) (g : Sources s p q k d)
    (mat : ArrayAt s w q (flat M)) (weights : ArrayAt s w 1 v) :
    ∃ t, Exec w transpose s t (transCost k d) ∧ High s t ∧
      ArrayAt t w p (flat (weighted M v)) ∧ UnchangedOutside s t p (d*k) := by
  let a := s.set 2 (.inl (d*k))
  let P (r : Fin 48) := r = 2 ∨ 24 ≤ r
  have keep : High s a := fun _ hi => Function.update_of_ne (by omega) _ _
  have room := h.leftEnd
  have dim : d*k < 2^w := by omega
  have init := exec_wordMul (dst := 2) g.cols g.rows h.cols h.dim dim
  obtain ⟨t,run,_,out,regs,rest⟩ := transSlots.spec P (b := 12) (element := ratio)
    (s := a) (z := fun i => .inr (flat (weighted M v) i))
    (fun i hi => by change i ≠ 3 ∧ i ≠ 10; unfold P at hi; omega) (by decide)
    (fun _ => rfl) g.one rfl g.dst dim room.le rfl (by
      intro u x e
      have f := keep.trans (t := x) (fun j hj => e.keep j (Or.inr hj))
      have mem : UnchangedOutside s x p u.val := e.rest
      obtain ⟨y,step,val,fr⟩ := ratio_spec u h (g.keep f)
        (mem.array mat (Or.inl h.packed))
        (mem.array weights (Or.inl (by have := h.weights; have := h.packed; omega))) e.idx
      exact ⟨_,step,val,(fr.reg 3 (by decide)).trans e.idx,
        fun i hi => fr.reg i (by unfold P at hi; simp; omega),fr.mem_eq⟩)
  exact ⟨_,init.seq run,keep.trans (fun i hi => regs i (Or.inr hi)),⟨room,out⟩,rest⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM

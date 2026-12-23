import Applications.Discrepancy.Projection.Columns.Forms

/-! Check every original constraint, including the dependent ones. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
open Matrix MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p q r w b i j k : ℕ} {s t a : X}
    {J : Matrix (Fin n) (Fin d) ℚ} {v : Fin d → ℚ}
    {E P : Matrix (Fin d) (Fin d) ℚ} {c : Fin d}

def square : Prog :=
  .seq (fetch 39 42) <| .seq (.op (.alu .mul 8 ![8,8])) <| .seq (.op (.alu .add 17 ![17,8]))
    (.op (.alu .wordAdd 3 ![3,25]))

def squares : Prog :=
  .seq (.op (.const 3 (.word 0))) <| .seq (.op (.const 17 (.rational 0)))
    (.loop (belowLength 3 26) square)

def sqCost (n : ℕ) := 1+(1+(n*(7+2)+2))

theorem squares_spec (h : Inputs s w p q r J v E P) (idx : s.regs 42 = .inl c.val) :
    ∃ t, Exec w squares s t (sqCost n) ∧ t.regs 17 = .inr (residual J P c) ∧
      Frame {3,8,10,11,17} ∅ s t := by
  let z := fun j => (J*P) j c * (J*P) j c
  let I := fun i (t : X) => High s t ∧ t.mem = s.mem ∧ t.regs 3 = .inl i ∧
    t.regs 17 = .inr (total z i)
  let a := (s.set 3 (.inl 0)).set 17 (.inr 0)
  have start : I 0 a := by
    refine ⟨fun b hb => ?_,rfl,rfl,by rw [total_zero]; rfl⟩
    simp [a,Data.set,show b ≠ 3 by omega,show b ≠ 17 by omega]
  have step (i : ℕ) (t : X) (g : I i t) (hi : i < n) :
      ∃ u, Exec w square t u 7 ∧ I (i+1) u := by
    let j : Fin n := ⟨i,hi⟩
    have l := h.keep g.1 g.2.1
    obtain ⟨x,run,val,_,fr⟩ := fetch_spec (c := c) (ptr := 39) (col := 42) j h.hd h.hn
      l.cols g.2.2.1 ((g.1 _ (by decide)).trans idx) l.ker l.jp (by decide)
    have aux : ∃ u, Exec w square t u 7 ∧ u.regs 3 = .inl (i+1) ∧
        u.regs 17 = .inr (total z (i+1)) := by
      rw [total_step _ j]
      exact ⟨_,thenDo 3 run <| thenDo 2 (exec_mul val val) <|
        thenDo 1 (exec_add (x := total z i) (y := z j)
          (by exact (fr.reg 17 (by decide)).trans g.2.2.2) rfl)
          (exec_wordAdd (u := i) (v := 1)
            (by exact (fr.reg 3 (by decide)).trans g.2.2.1)
            (by exact (fr.reg 25 (by decide)).trans l.one) (lt_of_le_of_lt hi h.hn)),rfl,rfl⟩
    obtain ⟨u,e,f,k⟩ := aux
    have keep := Frame.scratch e.within {3,8,10,11,17} (by decide)
    exact ⟨_,e,fun b hb => (keep.reg b (by simp; omega)).trans (g.1 _ hb),
      keep.mem_eq.trans g.2.1,f,k⟩
  obtain ⟨t,run,g⟩ := scanExact 3 26 h.hn I
    (fun _ _ f => ⟨f.2.2.1,(f.1 _ (by decide)).trans h.rows⟩) start step
  have e : Exec w squares s t (sqCost n) :=
    (exec_word (Nat.two_pow_pos w)).seq (exec_zero.seq run)
  exact ⟨_,e,by rw [g.2.2.2,total_end]; rfl,Frame.scratch e.within _ (by decide)⟩

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns

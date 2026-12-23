import Applications.Cut.Uniform.LocalSearch.Theory.Pass
import Algorithms.Graph.Cut.ChooseInput

/-! Score a tentative side, including the zero-denominator case, without
changing memory or the caller's cursor and incumbent score. -/
namespace UniformCut.RAM.Improve
open GraphAlgorithms Cut MatrixAlgorithms Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
variable {n m w : ℕ} {s : D} {G : GraphAlgorithms.Graph n m} {S : Finset (Fin n)}

def evaluate : Block :=
  .seq (.seq (.op (.const 0 (.word 0))) (.op (.const 2 (.word 0)))) <|
  .seq tally <| .seq (.seq (.op (.alu .toField 8 ![1])) <| .seq (.op (.alu .mul 4 ![4,8])) <|
  .seq (.op (.alu .sub 8 ![8,7])) <| (.op (.alu .mul 7 ![7,8]))) <|
  .seq (checkedDiv 4 7 8) (.op (.const 8 (.rational 0)))

structure Ready (G : GraphAlgorithms.Graph n m) (S : Finset (Fin n)) (s : D) : Prop where
  stored : OutputsSlice s.mem 0 (membership G S).cells
  len : s.regs 1 = .inl n
  one : s.regs 3 = .inl 1
  base : s.regs 6 = .inl (m*3+2)

theorem evaluate_spec (wide : 6 ≤ w) (fit : m*3+2+n ≤ 2^w)
    (stored : OutputsSlice s.mem 0 (membership G S).cells) :
    ∃ t, ExecWithin w evaluate s t (17*m+6*n+26) ∧ Ready G S t ∧
      t.regs 4 = .inr (sparsity G S) ∧ t.regs 7 = .inr (denom S) ∧ t.regs 8 = .inr 0 ∧
      Frame {i | i.val < 12} ∅ s t := by
  have size : (membership G S).cells.length ≤ 2^w := by
    rw [EnergyInput.size]; change m*3+1+(n+1) ≤ _; omega
  have start := (exec_word (s := s) (dst := 0) (Nat.two_pow_pos w)).seq
    (exec_word (dst := 2) (Nat.two_pow_pos w))
  obtain ⟨d,run,h⟩ := tally_spec G S (s := (s.set 0 (.inl 0)).set 2 (.inl 0))
    ⟨wide,size,rfl,rfl,stored⟩
  have card : d.regs 7 = .inr (S.card : ℝ) := by rw [h.acc,total_eq]
  let e := (((d.set 8 (.inr n)).set 4 (.inr (capacity G S * n))).set 8
    (.inr ((n:ℝ)-S.card))).set 7 (.inr (denom S))
  have arithmetic : Exec (M := real) (r := 24) w (.seq (.op (.alu .toField 8 ![1])) <| .seq (.op (.alu .mul 4 ![4,8])) <|
      .seq (.op (.alu .sub 8 ![8,7])) (.op (.alu .mul 7 ![7,8]))) d e 4 :=
    thenDo 3 (exec_toField h.len (by omega)) <|
    thenDo 2 (exec_mul (x := capacity G S) (y := (n:ℝ)) (by exact h.cap) rfl) <|
    thenDo 1 (exec_sub (x := (n:ℝ)) (y := S.card) rfl (by exact card))
      (exec_mul (x := (S.card:ℝ)) (y := (n:ℝ)-S.card) (by exact card) rfl)
  obtain ⟨t,div,val,_,keep⟩ := checkedDiv_spec (s := e) (a := 4) (b := 7) (flag := 8)
    (x := capacity G S * n) (y := denom S) w rfl rfl (by decide) (by decide)
  have full : ExecWithin w evaluate s (t.set 8 (.inr 0)) (17*m+6*n+26) := by
    have tail := (arithmetic.seq (div.seq (exec_zero (dst := 8)))).within
    exact (start.within.seq (run.seq tail)).mono (by omega)
  have f := Frame.scratch full {i | i.val < 12} (by decide)
  refine ⟨_,full,⟨keepSlice stored (fun i _ => congrFun f.mem_eq (0+i)),?_,?_,?_⟩,val,?_,rfl,f⟩
  · exact (keep.reg 1 (by decide)).trans h.len
  · exact (keep.reg 3 (by decide)).trans h.one
  · exact (keep.reg 6 (by decide)).trans h.base
  · exact (keep.reg 7 (by decide)).trans (show e.regs 7 = .inr (denom S) from rfl)

end
end UniformCut.RAM.Improve

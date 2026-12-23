import Applications.Cut.Uniform.SparseTests.Pricing.Run

/-! The initial live distribution consists of unit weights, one for
every edge and every nontrivial block. These survive normalization. -/
noncomputable section
namespace UniformCut.SparseTests.Pricing
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {m q p w : ℕ} {s : D}

def weightArgs (m p : ℕ) : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.const 2 (.word m))) <|
  .seq (.op (.alu .wordAdd 2 ![2,17])) <| .seq (.op (.const 4 (.word p)))
    (.op (.const 6 (.rational 1)))

def weights (m p : ℕ) : Block := .seq (weightArgs m p) (alloc 4 2 5 1 6)

theorem weights_spec (tests : s.regs 17 = .inl q) (one : 1 < 2^w) (room : p+(m+q) < 2^w) :
    ∃ t, ExecWithin w (weights m p) s t (4*(m+q)+8) ∧
      Holds t p (fun _ : Fin (m+q) => (1:ℝ)) ∧ Outside s t p (m+q) ∧
      t.regs 8 = s.regs 8 ∧ t.regs 17 = s.regs 17 ∧ t.regs 18 = s.regs 18 := by
  let I (d : D) := d.regs 2 = .inl (m+q) ∧ d.regs 1 = .inl 1 ∧ d.regs 6 = .inr 1
  have args : ∃ d, Exec w (weightArgs m p) s d 5 ∧ I d ∧ d.regs 4 = .inl p ∧
      d.mem = s.mem := by
    refine ⟨_,thenDo 4 (exec_word one) <| thenDo 3 (exec_word (by omega : m < 2^w)) <|
      thenDo 2 (exec_wordAdd (u := m) (v := q) rfl (by exact tests) (by omega)) <|
      thenDo 1 (exec_word (by omega : p < 2^w)) exec_one,⟨rfl,rfl,rfl⟩,rfl,rfl⟩
  obtain ⟨d,init,h,ptr,eq⟩ := args
  have fill := Record.Writer.fill (lo := p) (ptr := 4) (len := 2) (limit := 5)
    (one := 1) (value := 6) (n := m+q) (v := .inr 1) (I := I) room
    (by decide) (by decide) (by decide) (fun _ h => h) rfl (by
      intro a b ha keep _
      exact ⟨(keep 2 (by decide) (by decide)).trans ha.1,
        (keep 1 (by decide) (by decide)).trans ha.2.1,
        (keep 6 (by decide) (by decide)).trans ha.2.2⟩)
  obtain ⟨t,go,_,_,cells,rest⟩ := fill p d le_rfl (by simp) h ptr
  have run := init.within.seq go
  refine ⟨_,run.mono (by omega),?_,?_,Frame.saved run 8 (by rfl),
    Frame.saved run 17 (by rfl),Frame.saved run 18 (by rfl)⟩
  · intro i
    simpa using cells i.val (by simp)
  intro j hj
  exact (rest j (by simpa using hj)).trans (congrFun eq j)

end UniformCut.SparseTests.Pricing

import Applications.Cut.Nonuniform.Trial.Weight

/-! Reuse one working area for every grid computation. The register
embedding preserves both the signed weight and the enclosing counters. -/
namespace SC.TrialRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat)

variable {n w p q r i j t : ℕ} {s a b : X} {d : Fin n → Fin n → ℚ}
    {v : Fin n → ℚ} {σ : Index d → Bool} {x : Fin n} {u : Index d} {z : ℚ}

def arguments : Prog :=
  .seq (.op (.const 0 (.word 0))) <| .seq (.op (.const 1 (.word 1))) <|
    .seq (.op (.copy 2 30)) (.op (.copy 11 35))

def grid : Prog := .seq arguments (lift MeshRAM.call)

theorem grid_spec (h : Inputs s w r q p d v σ) (idx : s.regs 35 = .inl x.val)
    (rad : s.regs 12 = .inr z) :
    ∃ a, ExecWithin w grid s a (4+(12+MeshRAM.evalCost d z x)) ∧
      a.regs 9 = .inr (fastScore d z (mesh d z) v x) ∧ Stable s a 39 ∧ Away s a n := by
  have fit := h.room
  have lo := h.rp
  have := x.isLt
  have step : ∃ a, Exec w arguments s a 4 ∧ a.regs 0 = .inl 0 ∧ a.regs 1 = .inl 1 ∧
      a.regs 2 = .inl n ∧ a.regs 11 = .inl x.val := by
    exact ⟨_,thenDo 3 (exec_word (Nat.two_pow_pos w)) <|
      thenDo 2 (exec_word (by omega : 1 < 2^w)) <|
      thenDo 1 (exec_copy (n := n) (by exact h.len) (by omega))
        (exec_copy (n := x.val) (by exact idx) (by omega)),rfl,rfl,rfl,rfl⟩
  obtain ⟨a,prep,zero,one,len,row⟩ := step
  have f := Frame.scratch prep.within {0,1,2,11} (by decide)
  obtain ⟨b,run,out,away⟩ := MeshRAM.call_spec (s := view a) (d := d) (v := v) (x := x)
    (r := z) (w := w) zero one len row ((f.reg 12 (by decide)).trans rad)
    (h.vec.keep f.mem_eq) (h.mat.keep f.mem_eq) (lo.trans_lt (by omega))
  have keep : Stable s a 39 := stable prep.within (by decide)
  exact ⟨_,prep.within.seq (Registers.within bank run),(Registers.read bank a b 9).trans out,
    fun j hj le => (high a b j hj).trans (keep j hj le),
    fun j hj => (away j hj).trans (congrFun f.mem_eq j)⟩

def evaluate : Prog :=
  .seq signedWeight (.seq grid (.op (.alu .mul 9 ![38,9])))

def cost (d : Fin n → Fin n → ℚ) (x : Fin n) (u : Index d) :=
  let z := Radii.atRank d u
  2+(WeightRAM.cost z+7)+(4+(12+MeshRAM.evalCost d z x)+1)

theorem evaluate_spec (h : Inputs s w r q p d v σ) (row : s.regs 35 = .inl x.val)
    (idx : s.regs 36 = .inl u.val) :
    ∃ a, ExecWithin w evaluate s a (cost d x u) ∧ a.regs 9 = .inr (term d v σ x u) ∧
      Stable s a 38 ∧ Away s a n := by
  obtain ⟨a,applyWeight,rad,wgt,ka,mem⟩ := signedWeight_spec h idx
  have ha := h.keep (ka.cut (by decide)) (fun j _ => congrFun mem j)
  obtain ⟨b,evalGrid,out,kb,away⟩ := grid_spec ha ((ka 35 (by decide) (by decide)).trans row) rad
  have mul := exec_mul (w := w) (dst := 9) ((kb 38 (by decide) (by decide)).trans wgt) out
  exact ⟨_,applyWeight.seq (evalGrid.seq mul.within),rfl,
    ka.trans ((kb.cut (by decide)).trans (stable mul.within (by decide))),
    fun j hj => (away j hj).trans (congrFun mem j)⟩

end SC.TrialRAM

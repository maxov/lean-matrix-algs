import Applications.Cut.Nonuniform.Trial.Data

/-! Look up a selected radius and its second projection bit. Preserve
the radius for the grid call and save the signed weight across it. -/
namespace SC.TrialRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat)

variable {n w p q r i j t : ℕ} {s a b : X} {d : Fin n → Fin n → ℚ}
    {v : Fin n → ℚ} {σ : Index d → Bool} {x : Fin n} {u : Index d} {z : ℚ}

def sign : Prog :=
  .seq (loadAt 10 10 33 36) <| .seq (.op (.alu .toField 10 ![10])) <|
  .seq (.op (.alu .add 10 ![10,10])) <| .seq (.op (.const 11 (.rational 1))) <|
  .seq (.op (.alu .sub 10 ![10,11])) (.op (.alu .mul 38 ![10,23]))

theorem sign_spec {y : Bool} (base : s.regs 33 = .inl q) (idx : s.regs 36 = .inl i)
    (cell : s.mem (q+i) = .inl y.toNat) (val : s.regs 23 = .inr z)
    (fit : q+i < 2^w) (one : 1 < 2^w) :
    ∃ a, Exec w sign s a 7 ∧ a.regs 38 = .inr (rationalSign y*z) ∧
      Frame {10,11,38} ∅ s a := by
  have bit : y.toNat < 2^w := lt_of_le_of_lt (by cases y <;> decide) one
  let b : ℚ := y.toNat
  have eq : rationalSign y = b+b-1 := by unfold b; cases y <;> norm_num [rationalSign]
  have aux : ∃ a, Exec w sign s a 7 ∧ a.regs 38 = .inr ((b+b-1)*z) :=
    ⟨_,thenDo 5 (exec_loadWordAt base idx fit bit cell) <|
      thenDo 4 (exec_toField (i := y.toNat) rfl bit) <|
      thenDo 3 (exec_add (x := b) (y := b) rfl rfl) <| thenDo 2 exec_one <|
      thenDo 1 (exec_sub (x := b+b) (y := 1) rfl rfl)
        (exec_mul (x := b+b-1) (y := z) rfl (by exact val)),rfl⟩
  obtain ⟨a,run,out⟩ := aux
  rw [eq]
  exact ⟨a,run,out,Frame.scratch run.within _ (by decide)⟩

def signedWeight : Prog :=
  .seq (loadAt 12 12 32 36) (.seq (lift WeightRAM.weight) sign)

theorem signedWeight_spec (h : Inputs s w r q p d v σ) (idx : s.regs 36 = .inl u.val) :
    let y := Radii.atRank d u
    ∃ a, ExecWithin w signedWeight s a (2+(WeightRAM.cost y+7)) ∧
      a.regs 12 = .inr y ∧ a.regs 38 = .inr (rationalSign (σ u)*scaleWeight y) ∧
      Stable s a 38 ∧ a.mem = s.mem := by
  let y := Radii.atRank d u
  have read := exec_loadFieldAt (dst := 12) (tmp := 12) h.radius idx
    ((Nat.add_lt_add_left u.isLt _).trans h.radii.fit) (h.radii.cell u)
  let a := (s.set 12 (.inl (r+u.val))).set 12 (.inr y)
  obtain ⟨b,run,val,f⟩ := WeightRAM.weight_spec (s := view a) (q := y) w rfl
  let c := Registers.merge bank a b
  have weight : ExecWithin w (lift WeightRAM.weight) a c (WeightRAM.cost y) := Registers.within bank run
  have got : c.regs 23 = .inr (scaleWeight y) := (Registers.read bank a b 23).trans val
  have rad : c.regs 12 = .inr y := (Registers.read bank a b 12).trans (f.reg 12 (by decide))
  have mem : c.mem = s.mem := f.mem_eq
  have fit := h.fit
  have lo := h.rq
  unfold low MeshRAM.inner MeshRAM.keys MeshRAM.table at lo
  obtain ⟨e,choose,out,g⟩ := sign_spec (s := c) (w := w) ((high a b 33 (by decide)).trans h.signs)
    ((high a b 36 (by decide)).trans idx) ((congrFun mem _).trans (h.bits u)) got (by omega) (by omega)
  have all : ExecWithin w signedWeight s e (2+(WeightRAM.cost y+7)) :=
    read.within.seq (weight.seq choose.within)
  exact ⟨e,all,(g.reg 12 (by decide)).trans rad,out,stable all (by decide),g.mem_eq.trans mem⟩

end SC.TrialRAM

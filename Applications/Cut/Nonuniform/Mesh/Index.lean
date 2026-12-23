import Applications.Cut.Nonuniform.Mesh.Setup

/-! Compute the first grid position at which one vertex enters. A zero
grid step has exactly the same behavior as Lean's total quotient. -/
namespace SC.MeshRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n w : ℕ} {s a b : Scores.State} {d : Fin n → Fin n → ℚ} {v : Fin n → ℚ}
    {r : ℚ} {x : Fin n}

def fraction : Block :=
  .seq (loadAt 16 16 11 3) <| .seq (.op (.alu .sub 20 ![16,12])) (checkedDiv 20 14 18)

def index : Block := .seq fraction (IntegerSearch.ceil slots)
def indexCost (d : Fin n → Fin n → ℚ) (r : ℚ) (x : Fin n) := 7+(11*levels d r x+11)

theorem fraction_spec (z : Fin n) (h : Ready s w d v r x) (idx : s.regs 3 = .inl z.val) :
    ∃ a, Exec w fraction s a 7 ∧ a.regs 20 = .inr ((d x z-r)/(r / mesh d r)) := by
  have read := exec_loadFieldAt (dst := 16) (tmp := 16) h.atX idx (h.fits x z) (h.cell x z)
  let t := (s.set 16 (.inl (row x+z.val))).set 16 (.inr (d x z))
  have sub := exec_sub (w := w) (s := t) (dst := 20) (a := 16) (b := 12)
    (x := d x z) (y := r) rfl h.radius
  obtain ⟨a,div,out,_,_⟩ := checkedDiv_spec (a := 20) (b := 14) (flag := 18)
    (s := t.set 20 (.inr (d x z-r))) (x := d x z-r) (y := r/mesh d r)
    w rfl h.delta (by decide) (by decide)
  exact ⟨a,read.seq (sub.seq div),out⟩

theorem index_spec (z : Fin n) (h : Ready s w d v r x) (idx : s.regs 3 = .inl z.val) :
    ∃ a, ExecWithin w index s a (indexCost d r x) ∧ a.regs 23 = .inr (positions d r x z : ℚ) ∧
      Frame {16,18,20,21,22,23,24,25,26} ∅ s a := by
  obtain ⟨b,get,arg⟩ := fraction_spec z h idx
  obtain ⟨a,ceil,out,_⟩ := round_spec (k := positions d r x z) w arg le_rfl
  have bound : round (positions d r x z) ≤ 11*levels d r x+11 := by
    unfold round
    have := depth d r x z
    omega
  have run : ExecWithin w index s a (indexCost d r x) := get.within.seq (ceil.mono bound)
  exact ⟨a,run,out,Frame.scratch run _ (by decide)⟩

end SC.MeshRAM

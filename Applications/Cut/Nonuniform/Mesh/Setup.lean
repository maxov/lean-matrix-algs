import Applications.Cut.Nonuniform.Mesh.Ratio

/-! Increment the rounded maximum once. The step divides by this strictly
positive length even when the radius itself is zero. -/
namespace SC.MeshRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n w : ℕ} {s a b : Scores.State} {d : Fin n → Fin n → ℚ} {v : Fin n → ℚ}
    {r : ℚ} {x : Fin n}

def round (k : ℕ) := 11*Nat.clog 2 k+11

theorem round_spec {z : ℚ} {k : ℕ} (w : ℕ) (arg : s.regs 20 = .inr z) (le : ⌈z⌉₊ ≤ k) :
    ∃ a, ExecWithin w (IntegerSearch.ceil slots) s a (round k) ∧
      a.regs 23 = .inr (⌈z⌉₊ : ℚ) ∧ Frame {21,22,23,24,25,26} ∅ s a := by
  obtain ⟨a,run,out⟩ := IntegerSearch.ceil_spec (u := slots) (s := s) (x := z) w arg
  have h := Nat.clog_mono_right 2 le
  refine ⟨a,run.within.mono ?_,out,IntegerSearch.ceil_frame run.within⟩
  unfold IntegerSearch.ceilCost round
  split <;> omega

def setup : Block :=
  .seq maximum <| .seq (IntegerSearch.ceil slots) <|
    .seq (.op (.alu .add 6 ![23,7])) (.op (.alu .div 14 ![12,6]))

def setupCost (d : Fin n → Fin n → ℚ) (r : ℚ) :=
  (2+(n*n*(10+2)+2))+(round (mesh d r)+2)

theorem setup_spec (h : Layout s w d v r x) :
    ∃ a, ExecWithin w setup s a (setupCost d r) ∧ Ready a w d v r x := by
  obtain ⟨b,run,out⟩ := maximum_spec h
  have fr := Frame.scratch run.within {15,16,17,18,20} (by decide)
  obtain ⟨a,up,val,f⟩ := round_spec w out
    (show ⌈peak d r (n*n)⌉₊ ≤ mesh d r by rw [mesh_eq]; omega)
  have lay := (h.keep fr (by decide)).keep f (by decide)
  have add := exec_add (w := w) (dst := 6) val lay.unit
  let u := a.set 6 (.inr ((⌈peak d r (n*n)⌉₊ : ℚ)+1))
  have len : u.regs 6 = .inr (mesh d r : ℚ) := by simp [u,Data.set,mesh_eq]
  have div := exec_div (w := w) (s := u) (a := 12) (dst := 14) (x := r) lay.radius len
    (Nat.cast_ne_zero.mpr (mesh_pos d r).ne')
  have live : Layout u w d v r x := lay.keep (Frame.set ..) (by decide)
  exact ⟨_,run.within.seq (up.seq (add.seq div).within),live.keep (Frame.set ..) (by decide),len,rfl⟩

end SC.MeshRAM

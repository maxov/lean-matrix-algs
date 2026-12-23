import Algorithms.Matrix.Core.Copy
import Algorithms.Matrix.Vector.Kernel
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! A calling convention for rectangular linear maps. The caller chooses
the three bases and supplies the two dimensions. Each implementation runs
on *any* memory containing the matrix cells and query vector there. -/
namespace MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

variable {m n p q u w b : ℕ} {s t : D} {a : Cells} {x : Vec n} {code : Block}
    {A : Vec n →ₗ[ℝ] Vec m} {cost : Vec n → ℕ}

structure Args (s : D) (m n p q u : ℕ) : Prop extends Bounds s n where
  zero : s.regs 0 = .inl 0
  rows : s.regs 14 = .inl m
  matrix : s.regs 7 = .inl p
  source : s.regs 5 = .inl q
  dest : s.regs 4 = .inl u

/-- The data and query precede the result. One extra cell after the
matrix accommodates the dense kernel's final pointer increment. -/
structure Space (w m n p q u : ℕ) (a : Cells) : Prop where
  mat : p+a.length < u
  vec : q+n ≤ u
  room : u+m < 2^w

abbrev Live (i : Reg) := i = 0 ∨ i = 1 ∨ i = 14 ∨ 15 ≤ i.val

def Preserves (s t : D) := ∀ i, Live i → t.regs i = s.regs i

/-- A decidable sufficient condition, checked once on the finite instruction list. -/
def saves (p : Block) : Bool :=
  p.ops.all fun o => match Frame.destination o with
    | none => true
    | some i => decide (¬ Live i)

theorem preserves (run : ExecWithin w code s t b) (h : saves code) : Preserves s t := by
  intro i hi
  apply Frame.reg_of_untouched run
  intro o ho eq
  have := List.all_eq_true.mp h o ho
  simp [eq, hi] at this

def Implements (code : Block) (a : Cells) (A : Vec n →ₗ[ℝ] Vec m) (cost : Vec n → ℕ) : Prop :=
  ∀ {w p q u : ℕ} {s : D} {x : Vec n},
    Args s m n p q u → Space w m n p q u a → OutputsSlice s.mem p a → Holds s q x →
    ∃ t, ExecWithin w code s t (cost x) ∧ Writes w code s u m ∧
      Holds t u (A x) ∧ Preserves s t ∧ Outside s t u m

theorem of_keep (h : Keep s t) : Preserves s t :=
  fun i hi => h i ((show ∀ j : Reg, Live j → Protected j by decide +kernel) i hi)

theorem identity (n : ℕ) : Implements (copy 5) [] (LinearMap.id : Vec n →ₗ[ℝ] Vec n)
    (fun _ => 7*n+3) := by
  intro w p q u s x h sp _ vec
  obtain ⟨ha,hx,room⟩ := sp
  obtain ⟨t,run,confined,out,regs,frame⟩ := copy_spec (z := fun i => .inr (x i))
    h.toBounds h.dest h.source (by decide) (by omega : n < 2^w)
    room.le (by omega) (.inl hx) vec (fun _ => rfl)
  exact ⟨_,run.within.mono (by dsimp; omega),confined,out,of_keep regs,frame⟩

def diag : Block := .seq (.op (.alu .wordAdd 7 ![7,1])) (diagonal 7)

theorem diagonal_map (d : Vec n) :
    Implements diag (vectorEnc.encode (List.ofFn d)) (Matrix.diagonal d).mulVecLin
      (fun _ => 10*n+4) := by
  intro w p q u s x h sp data vec
  obtain ⟨ha,hx,room⟩ := sp
  rw [vector_length] at ha
  have step := exec_wordAdd (dst := 7) h.matrix h.one (by omega : p+1 < 2^w)
  let e := s.set 7 (.inl (p+1))
  obtain ⟨t,run,confined,out,_,frame⟩ := diagonal_spec (s := e) (x := d) (y := x)
    (p := p+1) (q := q) (out := u) (lhs := 7) ⟨h.one,h.len⟩ rfl h.source h.dest
    (by decide) room.le (by omega) (by omega) (by omega) (by omega) (.inl hx)
    (fun i => (vector_slice.mp data).2 i) (fun i => vec i)
  have exec := (step.seq run).within
  exact ⟨_,exec.mono (by dsimp; omega),
    AtOps.seq step.within (WritesIn.read rfl) confined,out,
    preserves exec (show saves diag from by decide),frame⟩

end
end MatrixAlgorithms.Operator

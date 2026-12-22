import Algorithms.Matrix.Vector.Scalar
import Algorithms.Machine.Algebraic.Winner

/-! Apply a certified scalar expression to a vector and a fixed right
operand. The source can be reused in place or copied to a fresh array. -/
noncomputable section
namespace MatrixAlgorithms.Scalar
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
variable {f : ℝ → ℝ → ℝ} (e : Scalar f) {n p q w : ℕ} {x : Vec n} {c : ℝ} {s : D}

def subFrom : Scalar (fun x y => y-x) :=
  ⟨_,1,binary_one rfl (fun _ _ _ _ x y => exec_sub y x)⟩

def broadcast (src : Reg) : Block :=
  update (.seq (.seq (loadAt 8 10 src 3) (.op (.copy 9 7))) e.code)

theorem broadcast_spec {src : Reg} (head : Bounds s n) (dest : s.regs 4 = .inl p)
    (source : s.regs src = .inl q) (live : Protected src) (fixed : s.regs 7 = .inr c)
    (fit : n < 2^w) (hp : p+n ≤ 2^w) (hq : q+n ≤ 2^w) (safe : q+n ≤ p ∨ p ≤ q)
    (hx : Holds s q x) :
    ∃ t, Exec w (e.broadcast src) s t (1 + (n * (3+e.cost+3+2) + 2)) ∧
      Writes w (e.broadcast src) s p n ∧
      Holds t p (fun i => f (x i) c) ∧ Keep s t ∧ Outside s t p n := by
  apply update_spec (b := 3+e.cost) head dest fit hp
  · simpa [readOnly,loadAt] using e.correct.1
  intro j d h
  have read := exec_loadFieldAt (tmp := 10) (dst := 8) ((h.keep src live).trans source)
    h.idx (by omega : q+j.val < 2^w) ((h.rest _ (by omega)).trans (hx j))
  let a := (d.set 10 (.inl (q+j.val))).set 8 (.inr (x j))
  have copy := exec_realCopy (s := a) (w := w) (a := 7) (b := 9) (u := c)
    ((h.keep 7 (by decide)).trans fixed)
  obtain ⟨t,run,val,fr⟩ := e.correct.2 w (a.set 9 (.inr c)) (x j) c rfl rfl
  refine ⟨t,(read.seq copy).seq run,val,(fr.reg 3 (by decide)).trans h.idx,?_,fr.mem_eq⟩
  intro i hi
  obtain ⟨_,ne8,ne9,ne10,_⟩ := protected_ne hi
  refine (fr.reg i (by simp [ne8,ne10])).trans ?_
  simp [a,Data.set,ne8,ne9,ne10]

end MatrixAlgorithms.Scalar

import Algorithms.Matrix.Operator.Bilinear
import Algorithms.Matrix.Dense.Layout

/-! Row-wise matrix-vector multiplication followed by a dot product.
The destination skips the left operand even for a matrix with no columns. -/
namespace MatrixAlgorithms.Bilinear
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

def denseMV : Block :=
  .seq Dense.locate <| .seq (.op (.alu .wordAdd 6 ![6,12])) <| .seq mv <|
  .seq (.op (.alu .wordAdd 2 ![12,0])) <| .seq (.op (.alu .wordAdd 4 ![14,1]))
  (.op (.alu .wordAdd 5 ![6,0]))

def denseImage (a : Dense.Input) := a.A.mulVec a.x
def denseCost (a : Dense.Input) := a.m*(9*a.n+11)+18

theorem dense_spec : MatVec (rows := Dense.Input.m) Dense.enc denseMV denseImage denseCost := by
  intro a w s zero stored room
  unfold dest at *
  rw [Dense.length] at room ⊢
  obtain ⟨len, x, nr, mat⟩ := Dense.unpack (a := a) stored
  obtain ⟨d, start, reg, mem⟩ := Dense.locate_spec a zero len nr (by omega : Dense.size a+1 < 2^w)
  have pos := exec_wordAdd (dst := 6) reg.dest reg.nr (by omega : Dense.size a+1+a.m < 2^w)
  let u := d.set 6 (.inl (Dense.size a+1+a.m))
  have data : Rows u (a.n+3) a.A :=
    fun i j => (congrFun mem _).trans (mat i j)
  have vec : Holds u 1 a.x := fun i => (congrFun mem _).trans (x i)
  obtain ⟨t, run, _, saved, keep, frame⟩ := mv_spec (s := u) (u := Dense.size a+1+a.m)
    (p := a.n+3) (q := 1) ⟨reg.one,reg.len⟩ reg.nr reg.left reg.right rfl
    (by unfold Dense.size; omega) (by unfold Dense.size; omega) room data vec
  have z : t.regs 0 = .inl 0 := (keep 0 (by decide)).trans reg.zero
  have one : t.regs 1 = .inl 1 := (keep 1 (by decide)).trans reg.one
  have rows : t.regs 12 = .inl a.m := (keep 12 (by decide)).trans reg.nr
  have yp : t.regs 14 = .inl (Dense.size a) := (keep 14 (by decide)).trans reg.endPtr
  have dp : t.regs 6 = .inl (Dense.size a+1+a.m) := (keep 6 (by decide)).trans rfl
  have finish := (exec_wordAdd (dst := 2) rows z (by omega : a.m+0 < 2^w)).seq
    ((exec_wordAdd (dst := 4) (a := 14) (b := 1) (u := Dense.size a) (v := 1)
      (by exact yp) (by exact one) (by omega)).seq
    (exec_wordAdd (dst := 5) (a := 6) (b := 0) (u := Dense.size a+1+a.m) (v := 0)
      (by exact dp) (by exact z) (by omega)))
  exact ⟨_, (start.within.seq (pos.within.seq (run.seq finish.within))).mono
    (by unfold denseCost; omega), ⟨one,rfl⟩, rfl, rfl, saved,
    fun i hi => (frame i hi).trans (congrFun mem _)⟩

theorem dense_linear :
    UniformComputableInO (enc Dense.enc Dense.Input.m) encReal (target denseImage)
      (fun b => b.a.m * (b.a.n+1)) (· + 1)
      (fun b w => Cslib.WordRAM.logWidth 8 (dest Dense.enc Dense.Input.m b.a) ≤ w) := by
  apply work (c := 24) dense_spec (by decide) (by decide)
  intro b
  simp only [denseCost, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm _ 9]
  omega

end
end MatrixAlgorithms.Bilinear

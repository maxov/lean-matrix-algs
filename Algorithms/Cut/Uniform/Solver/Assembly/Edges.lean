import Algorithms.Cut.Uniform.Solver.Assembly.Scales
import Algorithms.Cut.Uniform.Rounding.Theory.Conditioning
import Algorithms.Machine.Algebraic.Winner
import Algorithms.Matrix.Vector.Addresses

/-! Keep the scaled capacities for the sweep and write the raw
Laplacian weights into a second array for the occupation solves. -/
noncomputable section
namespace UniformCut.RAM.Assembly
open MatrixAlgorithms Kernel RAMLib RAMLib.Algebraic RealCut Conditioning
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m w p r v : ℕ} {s : D} {u lam : Vec m} {x : ℝ}
local notation "vs" => List.finRange n

def rawArgs (p : ℕ) : Block :=
  .seq (.op (.copy 6 4)) <| .seq (.op (.const 4 (.word p))) <|
    .seq (.op (.copy 5 16)) (.op (.copy 7 15))

def edgeArrays (m v p : ℕ) : Block :=
  .seq (unaryArgs m v p) <| .seq (scaleAt 12) <| .seq (rawArgs (p+m)) (squareRatios 6)

theorem edgeArrays_spec (mul : s.regs 7 = .inr (2*factor vs/x))
    (inv : s.regs 15 = .inr (ell vs)⁻¹) (price : s.regs 16 = .inl r)
    (data : Holds s v u) (costs : Holds s r lam)
    (cap : v+m ≤ p) (safe : r+m ≤ p) (one : 1 < 2^w) (room : p+m+m < 2^w) :
    let c := fun i => 2*factor vs*u i/x
    ∃ t, Exec w (edgeArrays m v p) s t (23*m+14) ∧ Holds t p c ∧
      Holds t (p+m) (raw vs c lam) ∧ Outside s t p (m+m) := by
  intro c
  obtain ⟨d,start,h,src,dst,mem⟩ := unaryArgs_spec one (by omega : v+m < 2^w)
    (by omega : p+m < 2^w) s
  have rate := (Frame.saved start.within 7 (by rfl)).trans mul
  have l := (Frame.saved start.within 15 (by rfl)).trans inv
  have ptr := (Frame.saved start.within 16 (by rfl)).trans price
  obtain ⟨e,pass,_,out,keep,rest⟩ := scaleAt_spec (x := u) h dst src (by decide) rate
    (by omega : m < 2^w) (by omega) (by omega) (.inl cap)
    (fun i => (congrFun mem _).trans (data i))
  have eq : (2*factor vs/x) • u = c := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,c]
    ring
  rw [eq] at out
  have prep' : ∃ f, Exec w (rawArgs (p+m)) e f 4 ∧ Bounds f m ∧ f.regs 6 = .inl p ∧
      f.regs 4 = .inl (p+m) ∧ f.regs 5 = .inl r ∧ f.regs 7 = .inr (ell vs)⁻¹ ∧ f.mem = e.mem := by
    refine ⟨_,thenDo 3 (exec_copy ((keep 4 (by decide)).trans dst) (by omega)) <|
      thenDo 2 (exec_word (by omega : p+m < 2^w)) <|
      thenDo 1 (exec_copy (n := r) (by exact (keep 16 (by decide)).trans ptr) (by omega))
        (exec_realCopy (u := (ell vs)⁻¹) (by exact (keep 15 (by decide)).trans l)),
      ⟨(keep 1 (by decide)).trans h.one,(keep 2 (by decide)).trans h.len⟩,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨f,args,head,left,target,right,factorInv,mem'⟩ := prep'
  obtain ⟨t,run,_,val,_,fr⟩ := squareRatios_spec (x := c) (y := lam) head left right target
    (by decide) factorInv room.le (by omega) (by omega) (by omega) (.inl le_rfl) (by omega)
    (fun i => (congrFun mem' _).trans (out i)) (fun i => by
      rw [mem',rest _ (by omega),mem,costs i])
  rw [show 23*m+14 = 4+(1+(m*8+2)+(4+(1+(m*15+2)))) by omega]
  refine ⟨_,start.seq (pass.seq (args.seq run)),?_,val,?_⟩
  · intro i
    rw [fr _ (by omega),mem',out i]
  intro j hj
  rw [fr _ (by omega),mem',rest _ (by omega),mem]

end UniformCut.RAM.Assembly

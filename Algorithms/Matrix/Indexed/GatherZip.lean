import Algorithms.Matrix.Indexed.Kernel
import Algorithms.Matrix.Vector.Scalar

/-! Apply a binary operation to a vector and a gathered vector.
The destination doubles as a temporary for the indexed reads. -/
noncomputable section
namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {m n w p q r v : ℕ} {s : D} {f : ℝ → ℝ → ℝ}
    {x : Vec m} {y : Vec n} {i : Fin m → Fin n}

def gatherZip (op : Scalar f) : Block :=
  .seq gather (.seq (.op (.copy 5 4)) (update (.seq (pair 6) op.code)))

theorem gatherZip_spec (op : Scalar f) (head : Bounds s m) (dst : s.regs 4 = .inl p)
    (base : s.regs 5 = .inl q) (val : s.regs 6 = .inl v) (keys : s.regs 7 = .inl r)
    (hp : p+m < 2^w) (hq : q+n ≤ 2^w) (hr : r+m ≤ 2^w) (hv : v+m ≤ 2^w)
    (safe : q+n ≤ p ∨ p+m ≤ q) (next : r+m ≤ p ∨ p ≤ r) (sep : v+m ≤ p ∨ p+m ≤ v)
    (hx : Holds s v x) (hy : Holds s q y) (hi : Indices s r i) :
    ∃ t, ExecWithin w (gatherZip op) s t (m*(18+op.cost)+7) ∧
      Holds t p (fun j => f (x j) (y (i j))) ∧
      (∀ j, Protected j → j ≠ 5 → t.regs j = s.regs j) ∧ Outside s t p m := by
  obtain ⟨u,get,_,col,keep,fr⟩ := gather_spec head dst base keys (by omega : m < 2^w)
    hp.le hq hr safe next hy hi
  have addr := (keep 4 (by decide)).trans dst
  have copy := exec_copy (dst := 5) addr (by omega : p < 2^w)
  let d := u.set 5 (.inl p)
  have data : Holds d v x := fun j => (fr _ (by omega)).trans (hx j)
  obtain ⟨t,go,_,out,k,rest⟩ := zip_spec (w := w) (s := d) (lhs := 6) (q := p) op.correct
    ⟨(keep 1 (by decide)).trans head.one,(keep 2 (by decide)).trans head.len⟩
    ((keep 6 (by decide)).trans val) rfl addr (by decide) hp.le (by omega) hv hp.le
    (by omega) (by omega) data col
  refine ⟨t,(get.seq (copy.seq go)).within.mono ?_,out,?_,
    fun j hj => (rest j hj).trans (fr j hj)⟩
  · simp only [Nat.mul_add]; omega
  intro j hj ne
  exact (k j hj).trans ((Function.update_of_ne ne _ _).trans (keep j hj))

end MatrixAlgorithms.Kernel

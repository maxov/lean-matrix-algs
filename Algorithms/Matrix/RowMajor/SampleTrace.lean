import Algorithms.Matrix.RowMajor.Layout
import Algorithms.Machine.Randomness.Online.Contract

/-! Estimate the trace from a single, exactly uniform diagonal position.
Only one matrix entry is read, even on paths that need multiple digits. -/
namespace MatrixAlgorithms.Dense.SampleTrace
open Cslib Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel Online
open Filter Topology
noncomputable section

def read : Flat.CPU 24 :=
  .seq (.op (.alu .wordMul 9 ![2,8])) <| .seq (.op (.alu .wordAdd 9 ![8,9])) <|
  .seq (loadAt 8 10 4 9) <| .seq (.op (.alu .toField 9 ![2])) (.op (.alu .mul 8 ![9,8]))

def code : Flat.Block 24 := .seq Uniform.sample (.cpu read)

variable {n p : ℕ} {x : D} {s : Source} {A : Mat n n}

def estimate (A : Mat n n) (i : Fin n) := n * A i i

theorem unbiased [NeZero n] (A : Mat n n) : Random.mean (estimate A) = A.trace := by
  simp only [Random.mean,estimate,← Finset.mul_sum,Fintype.card_fin,Matrix.trace,Matrix.diag_apply]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne n)

structure Input (s : Source) (x : D) (p : ℕ) (A : Mat n n) extends Uniform.Input s n x where
  base : x.regs 4 = .inl p
  roomA : p+n*n ≤ 2^s.width
  data : Holds x p (flat A)
  fit : code.size < 2^s.width

theorem lookup (h : Input s x p A) (i : Fin n) :
    ∃ y, GenericRAM.Exec s.width read (Uniform.state x n (2^s.bits) i.val) y 6 ∧
      y.regs 8 = .inr (estimate A i) ∧ y.mem = x.mem := by
  let z := Uniform.state x n (2^s.bits) i.val
  have off := offset_lt i i
  have room := h.roomA
  have fit : n < 2^s.width := by have := h.room; have := s.fits; omega
  have mul := exec_wordMul (s := z) (a := 2) (b := 8) (dst := 9) (i := n) (j := i.val)
    (by exact h.size) rfl fit (by omega) (by omega)
  have add := exec_wordAdd (x := z.set 9 (.inl (n*i.val))) (dst := 9) (a := 8) (b := 9)
    (u := i.val) (v := n*i.val) rfl rfl (by omega : i.val+n*i.val < 2^s.width)
  let e := (z.set 9 (.inl (n*i.val))).set 9 (.inl (i.val+n*i.val))
  have get := exec_loadFieldAt (s := e) (dst := 8) (tmp := 10) (base := 4) (index := 9)
    (a := p) (i := i.val+n*i.val) (by exact h.base) rfl
    (by omega : p+(i.val+n*i.val) < 2^s.width) (cell h.data i i)
  have run := thenDo 5 mul <| thenDo 4 add <| thenDo 2 get <|
    thenDo 1 (exec_toField (a := 2) (dst := 9) (by exact h.size) fit)
      (exec_mul (a := 9) (b := 8) (dst := 8) (x := (n:ℝ)) (y := A i i) rfl rfl)
  exact ⟨_,run,rfl,rfl⟩

def represents (x : D) (A : Mat n n) (i : Fin n) (out : Flat.Exit 24) :=
  out.1 = .inr (estimate A i) ∧ out.2.mem = x.mem

theorem contract (h : Input s x p A) :
    Contract (Flat.step s (code.program 8)) (0,x) Random.mean (represents x A)
      (2*s.cost+20) 2 (s.cost+17) (n/(↑(2^s.bits:ℕ):ℝ)) := by
  let : NeZero n := ⟨h.pos.ne'⟩
  have top := Flat.Placed.top (s := s) code 8 h.fit
  refine ⟨Random.mean_const _,fun v H f nn ok => ?_⟩
  have done (j : Fin n) : Bound (Flat.step s (code.program 8)) v
      (0+Uniform.sample.size,Uniform.state x n (2^s.bits) j.val) H 7 (v.pay 7 0 + f j) := by
    obtain ⟨y,path,out,mem⟩ := lookup h j
    have halt := Bound.halt (H := H) (v := v)
      (code.halt 8 (x := y) h.fit (by rw [out]; rfl)) (nn j) (ok j _ ⟨out,mem⟩)
    rw [show code.size = 0+Uniform.sample.size+read.size by simp [code,Flat.Block.size]] at halt
    have b := Bound.chain (top.right.cpu path) halt
    rw [← add_assoc,← Score.pay_add] at b
    exact b
  have b := Uniform.apply h.toInput top.left _ done
  refine b.mono le_rfl (by omega) ?_
  rw [Random.mean_add,Random.mean_const]
  unfold Uniform.loss Score.pay
  push_cast
  exact le_of_eq (by ring)

def value (a : Flat.Exit 24) : ℝ := a.1.elim (fun _ => 0) id

theorem limit (h : Input s x p A) :
    Tendsto (fun t => (run (Flat.step s (code.program 8)) t (0,x)).expectReal (observed value))
      atTop (𝓝 A.trace) := by
  let : NeZero n := ⟨h.pos.ne'⟩
  rw [← unbiased A]
  refine (contract h).expectation _ _ (∑ i, |estimate A i|) ?_ ?_ ?_ ?_
  · intro i; exact Finset.single_le_sum (f := fun j => |estimate A j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  · rw [Random.mean_add,Random.mean_const]
  · simp only [sub_eq_add_neg,Random.mean_add,Random.mean_const]
    simp [Random.mean,neg_div]
  · intro i a ha; simp [value,ha.1]

end
end MatrixAlgorithms.Dense.SampleTrace

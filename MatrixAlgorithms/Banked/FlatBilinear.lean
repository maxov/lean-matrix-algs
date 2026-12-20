import RealRAM.FlatTransfer

namespace RealRAM.Flat
open Bilinear
noncomputable section
variable {d : ℕ}

theorem scalarLoop (n : NatExpr d) (p : Cmd (d+1)) (e : Env d) (s : Memory) (k B : ℕ)
    (hk : n.read e s = k) (hb : n.peak e s ≤ B)
    (writes : ∀ i, ¬ p.writes (.nat i))
    (step : ∀ i < k, ∀ t : Memory, t.nat = s.nat → (run p (push i e) t).usage.peakNat ≤ B) :
    (run (.forRange n p) e s).usage.peakNat ≤ B := by
  apply Triple.loop_peak (P := (· = s)) n k B (fun _ _ t => t.nat = s.nat) _ _ s rfl
  · rintro _ rfl; exact ⟨hk,hb,rfl⟩
  · intro i hi _ _ t ht
    exact ⟨(funext fun j => (Code.frame p (push i e) t).nat j (writes j)).trans ht,step i hi t ht⟩

theorem dotPeak (s : Memory) (r : ℕ) (hr : s.nat 0 0 = r) :
    (run (inner 2 3 4 false) emptyEnv s).usage.peakNat ≤ r+4 := by
  apply max_le (show 4 ≤ r+4 by omega)
  unfold scatter
  apply scalarLoop (.load 0 (.lit 0)) _ emptyEnv (s.write 4 0 0) r _ hr (by
    simp only [NatExpr.peak,NatExpr.read,Memory.write,hr]; omega) (by simp [Code.writes,scalarBank])
  intro i hi t _
  change max (max 0 (max (max 4 0) (max (max 2 i) (max 3 i)))) 4 ≤ r+4
  omega

def densePeak (a : Input Dense.Mat) := a.rows*a.cols+a.rows+a.cols+4
def sparsePeak (a : Input Entries) := a.data.m+a.rows+a.cols+4

theorem dense_bound (a : Input Dense.Mat) (s : Memory) (h : (inputs dense).holds a s) :
    (run denseAlgorithm.program emptyEnv s).usage.peakNat ≤ densePeak a := by
  have natEq : (run denseProgram emptyEnv s).value.nat = s.nat :=
    funext fun i => (Code.frame denseProgram emptyEnv s).nat i (by
      simp [denseProgram,denseAt,rowAt,accumulateAt,Code.writes,Region.union,scalarBank])
  change max (run denseProgram emptyEnv s).usage.peakNat
    (run (inner 2 3 4 false) emptyEnv (run denseProgram emptyEnv s).value).usage.peakNat ≤ _
  unfold densePeak
  apply max_le _ ((dotPeak _ a.rows (by rw [natEq,h.1])).trans (by omega))
  apply scalarLoop (.load 0 (.lit 0)) _ emptyEnv s a.rows _ h.1 (by
    simp only [NatExpr.peak,NatExpr.read,h.1]; omega)
    (by simp [rowAt,accumulateAt,Code.writes,Region.union,scalarBank])
  intro i hi t ht
  change max (max (max i 0) 3)
    (run (.forRange (.load 0 (.lit 1)) (accumulateAt 0 1 3))
      (push i emptyEnv) (t.write 3 i 0)).usage.peakNat ≤ _
  apply max_le (by omega)
  apply scalarLoop _ _ _ _ a.cols _ (by change t.nat 0 1 = _; rw [ht,h.2.1])
    (by simp only [NatExpr.peak,NatExpr.read,Memory.write,ht,h.2.1]; omega)
    (by simp [accumulateAt,Code.writes,scalarBank])
  intro j hj u hu
  have bound := Nat.mul_le_mul_right a.cols hi
  rw [Nat.succ_mul,mul_comm i] at bound
  simp only [accumulateAt,run,NatExpr.eval,ScalarExpr.eval,ScalarExpr.peak,NatExpr.peak,
    NatExpr.read,Usage.append,hu,Memory.write,ht,h.2.1]
  change max (max i (max (max 3 i)
    (max (max 0 (max (max j (max (max (max 1 (max 0 a.cols)) i) (a.cols*i))) (j+a.cols*i)))
      (max 1 j)))) 3 ≤ _
  omega

theorem sparse_bound (a : Input Entries) (s : Memory) (h : (inputs sparse).holds a s) :
    (run sparseAlgorithm.program emptyEnv s).usage.peakNat ≤ sparsePeak a := by
  let p := COO.mul 0 1 2 0 1 3 false
  have natEq : (run p emptyEnv s).value.nat = s.nat :=
    funext fun i => (Code.frame p emptyEnv s).nat i (by
      simp [p,COO.mul,zeros,tabulate,scatter,Code.writes,Region.union,scalarBank])
  change max (run p emptyEnv s).usage.peakNat
    (run (inner 2 3 4 false) emptyEnv (run p emptyEnv s).value).usage.peakNat ≤ _
  unfold sparsePeak
  apply max_le _ ((dotPeak _ a.rows (by rw [natEq,h.1])).trans (by omega))
  let init : Program := zeros (.load 0 (.lit 0)) 3
  have z : (run init emptyEnv s).value.nat = s.nat :=
    funext fun i => (Code.frame init emptyEnv s).nat i (by simp [init,zeros,tabulate,Code.writes,scalarBank])
  unfold p COO.mul
  rw [run]
  apply max_le
  · apply scalarLoop (.load 0 (.lit 0)) _ emptyEnv s a.rows _ h.1 (by simp only [NatExpr.peak,NatExpr.read,h.1]; omega)
      (by simp [Code.writes,scalarBank])
    intro i hi t _
    change max (max i 0) 3 ≤ _
    omega
  obtain ⟨hm,row,col,_⟩ := h.2.2.1
  apply scalarLoop (.load 0 (.lit 2)) _ emptyEnv (run init emptyEnv s).value a.data.m _ ((congrFun (congrFun z 0) 2).trans hm)
    (by change max 2 (max 0 ((run init emptyEnv s).value.nat 0 2)) ≤ _; rw [z,hm]; omega)
    (by simp [Code.writes,scalarBank])
  intro i hi t ht
  let j : Fin a.data.m := ⟨i,hi⟩
  have e := ht.trans z
  change max (max (max i (max 1 (t.nat 1 i)))
    (max (max 3 (max i (max 1 (t.nat 1 i)))) (max (max 0 i)
      (max 1 (max i (max 2 (t.nat 2 i))))))) 3 ≤ _
  rw [e,row j,col j]
  have := (a.data.list.row j).isLt
  have := (a.data.list.col j).isLt
  omega

variable {w : ℕ}
theorem dense_flat (a : Input Dense.Mat) (m : Store w) (h : Represents (inputs dense) a m)
    (space : max (text denseAlgorithm.program).length (densePeak a) < 2^w) :
    ∃ t y, Halts (text denseAlgorithm.program) m t (3*(denseCost a+Dot.budget a.rows)+1) ∧
      GraphOf (target dense) a y ∧ Represents (scalarLayout 4) y t :=
  algorithm denseAlgorithm a m h (max_lt_iff.mp space).1 fun s hs =>
    (dense_bound a s hs).trans_lt (max_lt_iff.mp space).2

theorem sparse_flat (a : Input Entries) (m : Store w) (h : Represents (inputs sparse) a m)
    (space : max (text sparseAlgorithm.program).length (sparsePeak a) < 2^w) :
    ∃ t y, Halts (text sparseAlgorithm.program) m t (3*(sparseCost a+Dot.budget a.rows)+1) ∧
      GraphOf (target sparse) a y ∧ Represents (scalarLayout 4) y t :=
  algorithm sparseAlgorithm a m h (max_lt_iff.mp space).1 fun s hs =>
    (sparse_bound a s hs).trans_lt (max_lt_iff.mp space).2

end
end RealRAM.Flat

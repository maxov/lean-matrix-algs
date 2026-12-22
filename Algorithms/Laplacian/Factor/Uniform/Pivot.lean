import Algorithms.Laplacian.Factor.Common.Pool

/-! Select a uniformly random live vertex and remove it from the pool. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section

variable {M n q pc H B u c : ℕ} {s : Source} {x : Arena (n+1) M} {y : D}
    {V : Finset (Fin (n+1))} {v : Fin (q+1) → Fin (n+1)}
    {δ : ℝ} {program : Flat.Program 24} {score : Score (Flat.Exit 24)}

def pivot : Flat.Block 24 := .seq (.cpu read) (.seq Uniform.sample (.cpu remove))

theorem pivot_spec (h : Header x y) (pool : Pool.Machine.Stored V v x.pool y)
    (radix : ReadyRadix s x y) (hq : q+1 ≤ n+1) (fit : x.high < 2^s.width)
    (wide : 2*(q+1) ≤ 2^s.bits) (loss : (↑(q+1:ℕ):ℝ)/(↑(2^s.bits:ℕ):ℝ) ≤ δ)
    (place : Flat.Placed s program pc pivot)
    (f : Fin (q+1) → ℝ) (done : ∀ i z, Pick x V v y i z →
      Tally (Flat.step s program) score (pc+pivot.size,z) H B δ
        (u+(Tally.unitTime s+14)) (c+1) (f i)) :
    Tally (Flat.step s program) score (pc,y) H B δ u c (Random.mean f) := by
  have eq := x.layout
  let a := (y.set 5 (.inl (x.pool-1))).set 5 (.inl (2^s.bits))
  have run : Exec s.width read y a 2 :=
    thenDo 1 (exec_wordSub pool.base h.one (by omega) (by omega))
      (exec_read (a := x.pool-1) (v := .inl (2^s.bits)) rfl (by exact radix)
        (by omega) (decide_eq_true s.fits))
  apply Tally.cpu place.left run.within
  have src : Uniform.Input s (q+1) a := ⟨Nat.succ_pos _,wide,h.one,pool.size,rfl⟩
  apply Tally.uniform src place.right.left loss f
  intro i
  let z := Uniform.state a (q+1) (2^s.bits) i.val
  have hz : Header x z := ⟨⟨h.one,h.lengths,h.labels,h.weights,h.dim⟩,h.zero,h.size⟩
  have pz : Pool.Machine.Stored V v x.pool z :=
    ⟨pool.one,pool.size,pool.base,pool.labels,pool.inj,pool.mem⟩
  obtain ⟨t,pop,pick⟩ := remove_spec hz pz i rfl hq fit
  apply Tally.cpu place.right.right pop.within
  have post := done i t ⟨pick.pool,pick.left,pick.size,pick.reader,pick.mem⟩
  rw [show pc+pivot.size = pc+read.size+Uniform.sample.size+remove.size by
    simp [pivot,Flat.Block.size,add_assoc]] at post
  exact post.mono (by omega) le_rfl

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact

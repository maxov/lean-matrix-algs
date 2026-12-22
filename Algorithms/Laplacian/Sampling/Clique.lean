import Algorithms.Laplacian.Sampling.Quantile.Theory.Realize
import Algorithms.Laplacian.Sampling.Run
import Algorithms.Laplacian.Sampling.Clique.Bucket

/-! A random clique from the live star. No external tickets occur in
the layout. The output uses the standard three sparse edge arrays. -/
namespace GraphAlgorithms.Quantile.Machine.Bucket.Online
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online GraphAlgorithms.Elim
noncomputable section
variable {n p pc H B u q : ℕ} {s : RAMLib.Online.Source} {x : D} {L : Bag n} {k : Fin n}
    {δ : ℝ} {program : Flat.Program 24} {score : Score (Flat.Exit 24)}

def clique : Flat.Block 24 := .seq generate (.cpu (.seq Clique.prepare Clique.emit))

def cost (s : RAMLib.Online.Source) {d : ℕ} (v : Vec d) (t : Tape d) :=
  (119+2*Tally.unitTime s)*d+7*Elim.Incidence.shortCost v t+35

theorem clique_spec (h : Start s p (weights L k) x)
    (labels : ∃ y, x.regs 16 = .inl y ∧ y+degree L k ≤ p ∧ Indices x y (endpoint L k))
    (range : Range s (degree L k) δ) (wide : n ≤ 2^s.width)
    (place : Flat.Placed s program pc clique)
    (f : Tape (degree L k) → ℝ) (done : ∀ t z, Clique.Result (sampled L k t) p x z →
      Tally (Flat.step s program) score (pc+clique.size,z) H B δ
        (u+cost s (weights L k) t) (q+2*degree L k) (f t)) :
    Tally (Flat.step s program) score (pc,x) H B δ u q
      (∑ t, prob (weights L k) t * f t) := by
  apply generate_spec h range place.left f
  intro t y hy
  let a := sampled L k t
  have arr : Pairs p a.input.pairs y := by
    rw [show a.input.pairs = t from pairs _ _ t]
    exact hy.pairs
  obtain ⟨z,run,out⟩ := Clique.Bucket.finish_spec (a := a) h.toBounds ⟨h.weights,labels⟩
    h.room wide arr hy.ptr hy.dst hy.keep hy.mem
  apply Tally.cpu place.right run
  have post := done t z out
  rw [show pc+clique.size = pc+generate.size+(.seq Clique.prepare Clique.emit : Block).size by
    simp [clique,Flat.Block.size,add_assoc]] at post
  exact post.mono (by rw [show a.input.n = degree L k by rfl]; unfold cost time; exact le_of_eq (by ring))
    le_rfl

end
end GraphAlgorithms.Quantile.Machine.Bucket.Online

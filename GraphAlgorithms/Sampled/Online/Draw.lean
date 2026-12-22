import GraphAlgorithms.Sampled.Online.Pair

namespace GraphAlgorithms.Quantile.Machine.Bucket.Online
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online GraphAlgorithms.Elim
noncomputable section
variable {n p pc H B u q : ℕ} {s : RAMLib.Online.Source} {x y : D} {v : Vec n}
    {t : Tape n} {δ : ℝ} {program : Flat.Program 24} {score : Score (Flat.Exit 24)}

def hold : Block := .op (.copy 14 8)
def choose := (Weighted.sampler fast).sample
def pair : Flat.Block 24 :=
  .seq choose (.seq (.cpu hold) (.seq Uniform.sample (.cpu save)))

def pairTime (s : RAMLib.Online.Source) (v : Vec n) (a : Fin n) :=
  work v a+2*Tally.unitTime s+8

theorem joint (h : Index s p v x) (f : Pair n → ℝ) :
    h.toInput.law.payoff (fun i => Random.mean (fun j => f (i,j))) =
    ∑ b : Pair n, CliqueSample.mass v b.1 b.2 * f b := by
  rw [Fintype.sum_prod_type]
  unfold Random.Partition.payoff
  apply Finset.sum_congr rfl
  intro i _
  rw [Weighted.Input.law,Random.weighted_width]
  simp only [Random.mean,Fintype.card_fin]
  unfold CliqueSample.mass CliqueSample.total
  rw [← Finset.mul_sum]
  ring

theorem draw_pair (i : Fin n) (h : Buffers s p v x i.val t y) (range : Range s n δ)
    (place : Flat.Placed s program pc pair)
    (f : Pair n → ℝ) (done : ∀ b z, Buffers s p v x (i.val+1) (Function.update t i b) z →
      Tally (Flat.step s program) score (pc+pair.size,z) H B δ
        (u+pairTime s v b.1) (q+2) (f b)) :
    Tally (Flat.step s program) score (pc,y) H B δ u q
      (∑ b : Pair n, CliqueSample.mass v b.1 b.2 * f b) := by
  have index := h.index (Nat.zero_lt_of_lt i.isLt) range
  rw [← joint index]
  apply Tally.weighted index.toInput range.room (lookup index) (cap v) place.left range.loss
  intro a z out
  have hz := h.keep out.frame
  have fit : n < 2^s.width := by have := h.room; omega
  let m := z.set 14 (.inl a.val)
  have mv : Exec s.width hold z m 1 := exec_copy out.idx (a.isLt.trans fit)
  have hm := hz.keep (Frame.scratch mv.within _ (by decide))
  have uniform : Uniform.Input s n m := ⟨Nat.zero_lt_of_lt i.isLt,range.size,hm.one,hm.len,hm.radix⟩
  apply Tally.cpu place.right.left mv.within
  apply Tally.uniform uniform place.right.right.left range.uniform
  intro b
  let w := Uniform.state m n (2^s.bits) b.val
  have kept : Weighted.Scratch m w := by
    refine ⟨fun j hj => ?_,fun _ _ => rfl⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at hj
    simp [w,Uniform.state,Data.set,hj.1,hj.2.1]
  obtain ⟨r,run,buf⟩ := save_spec i a b (hm.keep kept) rfl rfl
  have post := done (a,b) r buf
  rw [show pc+pair.size = pc+choose.size+hold.size+Uniform.sample.size+save.size by
    simp [pair,Flat.Block.size,add_assoc]] at post
  apply Tally.cpu place.right.right.right run.within
  exact post.mono (by unfold pairTime; simp only; omega) le_rfl

end
end GraphAlgorithms.Quantile.Machine.Bucket.Online

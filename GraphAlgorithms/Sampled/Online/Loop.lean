import GraphAlgorithms.Sampled.Online.Draw

/-! Generate a batch of independent pairs, with all retry work charged
by the two sampler contracts. The deadline also counts the actual scan
charge of the selected tape. -/
namespace GraphAlgorithms.Quantile.Machine.Bucket.Online
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online GraphAlgorithms.Elim
noncomputable section
variable {n p pc H B u q : ℕ} {s : RAMLib.Online.Source} {x y : D} {v : Vec n}
    {δ : ℝ} {program : Flat.Program 24} {score : Score (Flat.Exit 24)}

def loop : Flat.Block 24 := .loop (belowLength 3 2) pair

def partialTime (s : RAMLib.Online.Source) (v : Vec n) (j : ℕ) (t : Tape n) :=
  (60+2*Tally.unitTime s)*j + 7*∑ i : Fin n, if i.val < j then min (skips v (t i).1) (Stride.cap n) else 0

def loopTime (s : RAMLib.Online.Source) (v : Vec n) (t : Tape n) :=
  (60+2*Tally.unitTime s)*n + 7*Elim.Incidence.shortCost v t + 2

theorem partial_step (s : RAMLib.Online.Source) (v : Vec n) (i : Fin n)
    (t : Tape n) (b : Pair n) :
    partialTime s v (i.val+1) (Function.update t i b) =
      partialTime s v i.val t+1+pairTime s v b.1+1 := by
  have eq (j : Fin n) :
      (if j.val < i.val+1 then min (skips v (Function.update t i b j).1) (Stride.cap n) else 0) =
      (if j.val < i.val then min (skips v (t j).1) (Stride.cap n) else 0) + (if j = i then min (skips v b.1) (Stride.cap n) else 0) := by
    by_cases e : j = i
    · subst j; simp
    rw [Function.update_of_ne e,ite_eq_right e,add_zero]
    split_ifs <;> first | rfl | omega
  simp only [partialTime,eq,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    pairTime,work,mul_add,mul_one]
  ring

theorem batch (h : Buffers s p v x 0 (fun i => (i,i)) y) (range : Range s n δ)
    (place : Flat.Placed s program pc loop)
    (f : Tape n → ℝ) (done : ∀ t z, Buffers s p v x n t z →
      Tally (Flat.step s program) score (pc+loop.size,z) H B δ
        (u+loopTime s v t) (q+2*n) (f t)) :
    Tally (Flat.step s program) score (pc,y) H B δ u q (∑ t, prob v t * f t) := by
  let P (j : ℕ) (t : Tape n) (a : ℝ) := ∀ z, Buffers s p v x j t z →
    Tally (Flat.step s program) score (pc,z) H B δ (u+partialTime s v j t) (q+2*j) a
  have one (i : Fin n) (t : Tape n) (g : Pair n → ℝ)
      (ih : ∀ b, P (i.val+1) (Function.update t i b) (g b)) :
      P i.val t (∑ b, CliqueSample.mass v b.1 b.2 * g b) := by
    intro z hz
    have room := hz.room
    have test := wordLt_eval (by omega : i.val < 2^s.width) (by omega : n < 2^s.width) hz.idx hz.len
    apply Tally.next (place.enter (test.trans (by simp)))
    apply draw_pair i hz range place.body g
    intro b w hw
    apply Tally.next place.back
    have post := ih b w hw
    rw [partial_step,show q+2*(i.val+1) = q+2*i.val+2 by omega] at post
    exact post.mono (by omega) le_rfl
  have last (t : Tape n) : P n t (f t) := by
    intro z hz
    have room := hz.room
    have test := wordLt_eval (by omega : n < 2^s.width) (by omega : n < 2^s.width) hz.idx hz.len
    apply Tally.chain (place.exit (test.trans (by simp)))
    have post := done t z hz
    exact post.mono (by simp [partialTime,loopTime,Elim.Incidence.shortCost,Elim.Incidence.cappedCost,Stride.cap,add_assoc]) le_rfl
  have start := Random.Batch.verify (fun b : Pair n => CliqueSample.mass v b.1 b.2)
    P one f last _ y h
  simpa only [partialTime,Nat.not_lt_zero,ite_false,Finset.sum_const_zero,mul_zero,add_zero]
    using! start

end
end GraphAlgorithms.Quantile.Machine.Bucket.Online

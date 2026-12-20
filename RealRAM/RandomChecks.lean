import MatrixAlgorithms.Banked.Freivalds
import RealRAM.FlatSampler

namespace RealRAM.Random.Tree
open Classical
noncomputable section
variable {α β : Type}

theorem depth_le (t : Tree α) (k : ℕ) (h : ∀ a j, t.Reaches a j → j ≤ k) :
    t.depth ≤ k := by
  induction t generalizing k with
  | leaf => exact Nat.zero_le _
  | fork l r hl hr =>
    have pos := h _ _ (Reaches.left (r := r) (l.walk_reaches (fun _ => false) 0))
    have a := hl (k-1) (fun a i e => by have := h a _ (.left e); omega)
    have b := hr (k-1) (fun a i e => by have := h a _ (.right e); omega)
    rw [depth]
    omega

/-- A path at depth d contributes 1/2^d to the joint law, including
when several leaves have the same observation. -/
def leaves (d : ℕ) : Tree α → List (α × ℕ)
  | .leaf a => [(a,d)]
  | .fork l r => l.leaves (d+1) ++ r.leaves (d+1)

theorem leaf_mass (t : Tree α) (f : α → ℕ → ℝ) (d : ℕ) :
    ((t.leaves d).map (fun v => f v.1 v.2 / 2^v.2)).sum =
      t.expect (fun a i => f a (d+i)) / 2^d := by
  induction t generalizing d with
  | leaf => simp [leaves,expect]
  | fork l r hl hr =>
    rw [leaves,List.map_append,List.sum_append,hl,hr,expect,pow_succ]
    simp only [add_assoc,add_comm 1]
    ring

/-- The second failure bound is needed only on first-stage successes.
The continuation sees the actual outcome and may choose its law adaptively. -/
theorem conditional_union (t : Tree α) (next : α → Tree β)
    (bad : α → Prop) (err : α → β → Prop) (p q : ℝ) (hq : 0 ≤ q)
    (first : t.prob (fun a _ => bad a) ≤ p)
    (second : ∀ a i, t.Reaches a i → ¬ bad a → (next a).prob (fun b _ => err a b) ≤ q) :
    (t.bind (fun a => (next a).bind (fun b => .leaf (a,b)))).prob
      (fun r _ => bad r.1 ∨ err r.1 r.2) ≤ p + q := by
  apply le_trans _ (add_le_add_left first q)
  unfold prob
  simp only [expectation_bind,expect]
  rw [add_comm _ q]
  have eq := t.linear (fun _ _ => q) (fun a _ => if bad a then 1 else 0) 1
  rw [const,one_mul] at eq
  rw [← eq]
  apply mono_on
  intro a i h
  by_cases e : bad a
  · simp [e,const,hq]
  simp only [e,false_or,ite_false,one_mul,add_zero]
  exact second a i h e

end
end RealRAM.Random.Tree

namespace RealRAM.Flat
open Random Random.Sample
noncomputable section
theorem sampler_finite (n k : ℕ) (hn : 0 < n) (s : Memory)
    (hs : s.nat 0 0 = n) (hk : s.nat 0 1 = k) (w : ℕ)
    (space : (binary sampler).length < 2^w) (wide : max k (2*n+5) < 2^w) :
    Tree.uniform (k*width n) (fun ω => fails
      (drive (binary sampler) (3*cap n k+1) 0 (pack w s,start ω 0)) (by omega)) = reject n ^ k := by
  apply sampler_failure n k hn s hs hk space wide
  apply Tree.depth_le
  intro a j h
  obtain ⟨ω,e⟩ := h.tape
  have r := (paths hn hs hk ω 0).2.2.1
  simpa only [RandomCode.execute,e] using r
end
end RealRAM.Flat

namespace RealRAM.Freivalds
noncomputable section
open Random

theorem time (a : Input) (s : Memory) (h : inputs.holds a s) (ω : Tape) (i : ℕ) :
    (program.execute s ω i).result.usage.steps ≤ 60*(1+a.k*(a.n^2+a.n+1)) := by
  refine (measured h ω i).2.2.2.2.trans ?_
  unfold work price
  ring_nf
  omega

theorem zeroTrials (a : Input) (s : Memory) (h : inputs.holds a s) (z : a.k = 0) (ω : Tape) :
    let r := program.execute s ω 0
    r.bits = 0 ∧ r.result.usage.steps = 6 ∧ flag r.result.value = 0 := by
  have e : (run (Sample.setReg 3 (.lit 0)) emptyEnv s).value.nat 0 2 = 0 :=
    (Data.nat h (b := 3) (by decide) 0).count.trans z
  simp only [RandomCode.execute,program,RandomCode.law,Sample.chain_walk,
    Tree.walk,Sample.charge_walk,NatExpr.eval,NatExpr.read,e,repeatUntil]
  exact ⟨trivial,rfl,by change flag (s.writeNat 3 0 0) = 0; simp [flag,Memory.writeNat]⟩
end
end RealRAM.Freivalds

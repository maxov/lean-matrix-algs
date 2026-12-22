import Algorithms.Graph.FairFlow.Apply
import Algorithms.Machine.Randomness.Sampling.Words.Layout

/-! One fair bit for each level, recursion depth, game round and vertex.
The row for a given depth is shared by all disjoint calls at that depth. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Cslib RAMLib.Words Finset
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E)

def signCount (b n : ℕ) := b * (depth b * (gameRounds b (confidence b b) * n))

def signLayout (b : ℕ) (e : V ≃ Fin (Fintype.card V)) :
    Layout (signCount b (Fintype.card V)) 1 (Tape V b (confidence b b)) :=
  Layout.rows b (Layout.rows (depth b)
    (Layout.rows (gameRounds b (confidence b b)) (Layout.bits e)))

def signAddr {b : ℕ} (e : V ≃ Fin (Fintype.card V))
    (i : Fin b) (j : Fin (depth b)) (r : Fin (gameRounds b (confidence b b))) (v : V) :
    Fin (signCount b (Fintype.card V)) :=
  finProdFinEquiv (i,finProdFinEquiv (j,finProdFinEquiv (r,e v)))

omit [DecidableEq V] in
theorem sign_value {b : ℕ} (e : V ≃ Fin (Fintype.card V))
    (t : Buffer (signCount b (Fintype.card V)) 1)
    (i : Fin b) (j : Fin (depth b)) (r : Fin (gameRounds b (confidence b b))) (v : V) :
    (t (signAddr e i j r v)).val = (signLayout b e t i j r v).toNat := by
  change (t (signAddr e i j r v)).val = (finTwoEquiv (t (signAddr e i j r v))).toNat
  generalize t (signAddr e i j r v) = a
  fin_cases a <;> rfl

omit [DecidableEq V] in
theorem sign_read {b p : ℕ} {t : State} (e : V ≃ Fin (Fintype.card V))
    (h : Written p (signCount b (Fintype.card V)) 1
      (start p (signCount b (Fintype.card V)) 1) t)
    (i : Fin b) (j : Fin (depth b)) (r : Fin (gameRounds b (confidence b b))) (v : V) :
    t.mem (p+(signAddr e i j r v).val) =
      (signLayout b e (words p (signCount b (Fintype.card V)) 1 t) i j r v).toNat := by
  rw [written_at h]
  exact sign_value e _ i j r v

theorem signCount_le {b : ℕ} (pos : 0 < b) (n : ℕ) :
    signCount b n ≤ 6193152*b^4*n := by
  unfold signCount depth
  calc
    _ ≤ b * (72*b * (86016*b^2 * n)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (rounds_le pos)))
    _ = _ := by ring

def signWidth (b : ℕ) := 5*b+23

omit [DecidableEq V] in
theorem Input.sign_fit {G : Network V E} {b : ℕ} (g : G.Input b) :
    WordRAM.Fits (signWidth b) (0 + signCount b (Fintype.card V)) := by
  rw [WordRAM.Fits,zero_add,signWidth,Nat.mul_comm 5 b,pow_add,pow_mul]
  refine (signCount_le g.pos _).trans_lt ?_
  calc
    _ ≤ 6193152*(2^b)^4*2^b := Nat.mul_le_mul (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _)) g.card_bound.1
    _ = (2^b)^5 * 6193152 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left (by decide) (by positivity)


theorem sign_wide (b : ℕ) : WordRAM.Fits (signWidth b) 2 := by
  unfold WordRAM.Fits signWidth
  exact lt_of_lt_of_le (by decide : 2 < 2^23) (Nat.pow_le_pow_right (by decide) (by omega))

variable [DecidableEq E]

def SampleOK (t : G.Sample) :=
  let b := G.autoBits
  let K := qualityBound b (confidence b b)
  let ps := G.sampled t
  G.solverGraph.computedCalls b t ∧ memberships univ ps = (b+1)*Fintype.card V ∧
    G.Approximates ps K ∧ K ≤ 2^56*(b:ℝ)^7 ∧ G.Evaluates ps K (fairWidth b)

/-- Transfer an event on the hierarchy tape to the output of the
word RAM generator with the same failure bound. -/
def BitRun (b : ℕ) (e : V ≃ Fin (Fintype.card V)) (P : Tape V b (confidence b b) → Prop) :=
    let n := signCount b (Fintype.card V)
    let src := run .word (signWidth b) 0 n 1
    n ≤ 6193152*b^4*Fintype.card V ∧ time .word n 1 = 6*n+3 ∧
    src.IsQueryBounded n ∧ OracleComp.QueriesSatisfy (· = 1) src ∧
    (∀ cfg ∈ src.support, ∃ t, cfg = .halted 0 t ∧ Written 0 n 1 (start 0 n 1) t) ∧
    src.expectReal (fun cfg => miss (P (signLayout b e (observe 0 n 1 cfg)))) ≤
      1/2^b

omit [DecidableEq E] in
theorem Input.bits {G : Network V E} {b : ℕ} (g : G.Input b)
    (e : V ≃ Fin (Fintype.card V)) {P : Tape V b (confidence b b) → Prop}
    (h : SC.risk P ≤ 1/2^b) : BitRun b e P := by
  exact ⟨signCount_le g.pos _, Layout.coins (signLayout b e)
    g.sign_fit (sign_wide b) (P := P) h⟩

abbrev Generated (e : V ≃ Fin (Fintype.card V)) (P : G.Sample → Prop) :=
  BitRun G.autoBits e P

omit [DecidableEq E] in
theorem sampled_law (e : V ≃ Fin (Fintype.card V)) {P : G.Sample → Prop}
    (h : SC.risk P ≤ 1/2^G.autoBits) : G.Generated e P :=
  G.normalized_input.bits e h

/-- The flat Frontier generator halts on every branch. Its output
determines one family that works for every demand on the input network. -/
theorem sampled_bits (e : V ≃ Fin (Fintype.card V)) :
    let b := G.autoBits
    let n := signCount b (Fintype.card V)
    let src := run .word (signWidth b) 0 n 1
    n ≤ 6193152*b^4*Fintype.card V ∧ time .word n 1 = 6*n+3 ∧
    src.IsQueryBounded n ∧ OracleComp.QueriesSatisfy (· = 1) src ∧
    (∀ cfg ∈ src.support, ∃ t, cfg = .halted 0 t ∧ Written 0 n 1 (start 0 n 1) t) ∧
    src.expectReal (fun cfg => miss (G.SampleOK (signLayout b e (observe 0 n 1 cfg)))) ≤
      1/2^b :=
  G.sampled_law e G.sampled_evaluates

end GraphAlgorithms.Congestion.Network

import Algorithms.Graph.Congestion.Theory.LeafLabels
import Algorithms.Graph.Congestion.Theory.TrialRisk

/-! The complete randomized partition construction on a finite tape.
All choices in the local algorithms are made before sampling. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset SC
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [FairRoutine V E]
  (G : Network V E) (b c : ℕ)

abbrev Record (V : Type) := List (V → V) × List (Finset V)
abbrev Tape (V : Type) (b c : ℕ) := Fin b → Fin (depth b) → Draw V b c

def levelLabels (ps : List (V → V)) (a : Fin (depth b) → Draw V b c) :=
  G.leafLabels ps b c vertexOrder (depth b) univ a

def advance (s : Record V) (a : Fin (depth b) → Draw V b c) : Record V :=
  (s.1 ++ [(G.levelLabels b c s.1 a).name],s.2 ++ (G.trial s.1 b c (depth b) univ a).2)

def generate (t : Tape V b c) := play (G.advance b c) b ([],[]) t

def confidence (b k : ℕ) := 7 + 3*b + k

variable {G b c}

theorem Build.advance {s : Record V} {a : Fin (depth b) → Draw V b c}
    (prev : G.Build b c s.1 s.2) (ok : G.passes s.1 b c (depth b) univ a) :
    G.Build b c (G.advance b c s a).1 (G.advance b c s a).2 :=
  prev.extendNamed ok (G.leafLabels_root s.1 b c vertexOrder vertexOrder_perm a).2.2

theorem generate_length (t : Tape V b c) : (G.generate b c t).1.length = b := by
  have len : ∀ i s, (s : Record V).1.length = i → ∀ a, (G.advance b c s a).1.length = i+1 :=
    fun _ _ h _ => by simp [advance,h]
  simpa [generate] using play_invariant (I := fun i s => s.1.length = i)
    len (i := 0) (s := ([],[])) rfl t

theorem Input.level_passes (g : G.Input b) (c : ℕ) (s : Record V) :
    risk (G.passes s.1 b c (depth b) univ) ≤
      depth b * (Fintype.card V : ℝ) * (1/2^c) := by
  have init : G.Reach (last id s.1) univ 0 (conductance b) := by
    intro S
    simp [inside,incident,degree,label_eq]
  have size : (1-1/(36*2))^depth b * G.weight (last id s.1) univ < 1 := by
    simpa [depth] using shrink_bits (t := 2) (by decide) b _ (g.volume (last id s.1) univ)
  have ub := g.trial c (zero_add _) init size
  rw [card_univ] at ub
  exact ub

theorem Input.level (g : G.Input b) (c : ℕ) (s : Record V)
    (prev : G.Build b c s.1 s.2) :
    risk (fun a => G.Build b c (G.advance b c s a).1 (G.advance b c s a).2) ≤
      depth b * (Fintype.card V : ℝ) * (1/2^c) := by
  have ub := g.level_passes c s
  exact (risk_mono (fun _ h => prev.advance h)).trans ub

omit [DecidableEq V] in
theorem confidence_bound (size : 4*(Fintype.card V : ℝ)^3 ≤ 2^b) (k : ℕ) :
    (b:ℝ) * (depth b * (Fintype.card V : ℝ) * (1/2^confidence b k)) ≤ 1/2^k := by
  have nv : (Fintype.card V : ℝ) ≤ (2:ℝ)^b := by
    by_cases z : Fintype.card V = 0
    · simp [z]
    have ge : 1 ≤ (Fintype.card V : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
    exact (le_trans (le_self_pow₀ ge (by decide : 3 ≠ 0)) (by linarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card V)) 3]))
  have nb : (b:ℝ) ≤ 2^b := by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
  have top : (b:ℝ) * depth b * Fintype.card V ≤ 2^(7+3*b) := by
    unfold depth
    push_cast
    calc
      _ ≤ (2:ℝ)^b * (2^7 * 2^b) * 2^b := by gcongr; norm_num
      _ = _ := by rw [pow_add,mul_comm 3,pow_mul]; ring
  rw [confidence,pow_add,← mul_assoc,← mul_assoc,mul_one_div,
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact mul_le_mul_of_nonneg_right top (by positivity)

theorem Input.randomized (g : G.Input b) (k : ℕ) :
    let c := confidence b k
    risk (fun t : Tape V b c => let (ps,xs) := G.generate b c t; G.Build b c ps xs ∧
      (∀ w : V → ℕ, (xs.map (fun C => ∑ v ∈ C, w v)).sum ≤ b * depth b * ∑ v, w v) ∧
      (∀ d, (∀ R ∈ levels id ps, G.Tests R d) → G.Routes d (qualityBound b c))) ≤ 1/2^k := by
  let c := confidence b k
  have h := risk_play (I := fun s : Record V => G.Build b c s.1 s.2)
    (step := G.advance b c) (by positivity : 0 ≤ depth b * (Fintype.card V : ℝ) * (1/2^c))
    (g.level c) b (s := ([],[])) Build.start
  apply le_trans _ (h.trans (confidence_bound g.size k))
  apply risk_mono
  intro t ok
  have tr : G.Build b c (G.generate b c t).1 (G.generate b c t).2 := ok
  have len := generate_length (b := b) (c := c) (G := G) t
  exact ⟨tr,fun w => by have le := tr.work w; rw [len] at le; exact le,fun _ => tr.routes g len⟩

end GraphAlgorithms.Congestion.Network

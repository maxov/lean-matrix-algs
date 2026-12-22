import Algorithms.Graph.Congestion.Theory.Visits

/-! Check the oracle preconditions at the exact prefixes used by
the sampled construction. This distinguishes visits to the same
vertex set made at different levels of the hierarchy. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset SC
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [FairRoutine V E]
  (G : Network V E) (b k : ℕ)

def supplied (s : Record V) (a : Fin (depth b) → Draw V b k) :=
  ∀ C ∈ (G.trial s.1 b k (depth b) univ a).2, G.Equipped b k s.1 C

variable {G b k}

theorem Input.provision {n : ℕ} (g : G.Input b) {s : Record V}
    (prev : G.Build b k s.1 s.2) (len : s.1.length + n = b)
    (t : Fin n → Fin (depth b) → Draw V b k)
    (ok : During (G.advance b k) (fun r => G.passes r.1 b k (depth b) univ) n s t) :
    During (G.advance b k) (G.supplied b k) n s t := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    have run : G.Cluster (last id s.1) (conductance b) (gameRounds b k) (depth b) univ
        (G.trial s.1 b k (depth b) univ (t 0)).1 (G.trial s.1 b k (depth b) univ (t 0)).2 :=
      ok.1
    refine ⟨?_,ih (s := G.advance b k s (t 0)) (prev.advance ok.1)
      (by simp [advance]; omega) (Fin.tail t) ok.2⟩
    intro C mem
    have init : G.Reach (last id s.1) univ 0 (conductance b) := by
      intro S
      simp [inside,incident,degree,label_eq]
    obtain ⟨nz,flow⟩ := run.boundary g.pos (zero_add _) init mem
    have l : s.1.length ≤ b := by omega
    exact ⟨lt_of_le_of_ne (G.weight_nonneg _ _) (Ne.symm nz),
      g.game_ready l (prev.chain g.pos) flow,g.trim_ready l (prev.chain g.pos) flow⟩

theorem Input.provisioned (g : G.Input b) (c : ℕ) :
    let k := confidence b c
    risk (fun t : Tape V b k =>
      During (G.advance b k) (G.supplied b k) b ([],[]) t ∧
        G.Build b k (G.generate b k t).1 (G.generate b k t).2) ≤ 1/2^c := by
  let k := confidence b c
  have h := risk_during (I := fun s : Record V => G.Build b k s.1 s.2)
    (step := G.advance b k) (check := fun s => G.passes s.1 b k (depth b) univ)
    (by positivity : 0 ≤ depth b * (Fintype.card V : ℝ) * (1/2^k))
    (fun s old => (risk_mono fun a ok => ⟨ok,old.advance ok⟩).trans (g.level_passes k s))
    b (s := ([],[])) Build.start
  apply le_trans _ (h.trans (confidence_bound g.size c))
  exact risk_mono fun t ok => ⟨g.provision (s := ([],[])) Build.start (zero_add _) t ok.1,ok.2⟩

end GraphAlgorithms.Congestion.Network

import Algorithms.Graph.Congestion.SplitRounds
import Algorithms.Graph.Congestion.MatchingRun
import Algorithms.Matrix.Indexed.Compact
import Algorithms.Graph.Congestion.BuildLayer

/-! A trace of separately initialized COO calls for the projections in
one full game. The observation at each round is the projection used by
the actual transition on that tape, restricted to the current region. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open SC MatrixAlgorithms Finset
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  (G : Network V E) (A : Finset V) (w : ℕ)
  (step : Position V → (V → Bool) → Position V)

def runStack : (n : ℕ) → Position V → G.Stack A → (Fin n → V → Bool) → ℕ → Prop
  | 0,_,_,_,cost => cost = 0
  | n+1,s,ls,t,cost =>
    ∃ (next : G.Stack A) (a build b : ℕ), cost = a+build+b ∧
      Calls w ls (COO.pack A (fun v => sg (t 0 v))) (COO.pack A (projection s.rows (t 0))) a ∧
      G.AppendRun A w s (step s (t 0)) ls next build ∧
      runStack n (step s (t 0)) next (Fin.tail t) b

def Projections (n : ℕ) (s : Position V) (t : Fin n → V → Bool) (cost : ℕ) :=
  G.runStack A w step n s [] t cost

def projectionWidth (n m : ℕ) := max 8 ((14*(n+2*m)+6).log2+1)

variable {G A w step} {P : V → V} {φ T : ℝ} {b k : ℕ}

theorem projection_fits (G : Network V E) (A : Finset V)
    (wide : projectionWidth (Fintype.card V) (Fintype.card E) ≤ w) :
    8 ≤ w ∧ 3*G.entryLimit A + 2*A.card + 6 < 2^w := by
  obtain ⟨lo,hi⟩ := max_le_iff.mp wide
  refine ⟨lo,?_⟩
  have top : G.regionSize A ≤ Fintype.card V + 2*Fintype.card E :=
    (G.region_mono (subset_univ A)).trans G.records_total.le
  have := G.entry_limit A
  have := G.induced_size A
  exact lt_of_le_of_lt (by omega : _ ≤ 14*(Fintype.card V+2*Fintype.card E)+6)
    (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) hi))

theorem Strategy.projections (h : G.Strategy P A φ T step) (g : G.Game P A φ T)
    (wide : projectionWidth (Fintype.card V) (Fintype.card E) ≤ w)
    (n : ℕ) (t : Fin n → V → Bool) :
    ∃ a, G.Projections A w step n (.start A) t a ∧ a ≤ n*n*G.projectionCost A := by
  obtain ⟨width,room⟩ := G.projection_fits A wide
  suffices run : ∀ m i s (ls : G.Stack A), i+m = n → G.Legal P A φ T i s →
      G.LayerHistory A s ls → ls.length ≤ i →
      ∀ t : Fin m → V → Bool, ∃ a, G.runStack A w step m s ls t a ∧
        a ≤ m*n*G.projectionCost A by
    exact run n 0 _ [] (zero_add n) g.start
      (fun ε => by simp [Position.start,projection_initial]) le_rfl t
  intro m
  induction m with
  | zero => exact fun _ _ _ _ _ _ _ _ => ⟨0,rfl,Nat.zero_le _⟩
  | succ m ih =>
    intro i s ls len legal hist depth u
    have ok := h i s legal (u 0)
    obtain ⟨next,c,setup,newHist,larger,hc⟩ := ok.append_run legal.subset g hist width room
    obtain ⟨a,call,ha⟩ := calls_bound ls (COO.pack A (fun v => sg (u 0 v))) width room
    rw [← hist (u 0)] at call
    obtain ⟨b,rest,hb⟩ := ih (i+1) _ next (by omega) (ok.legal g legal)
      newHist (by omega) (Fin.tail u)
    refine ⟨a+c+b,⟨next,a,c,b,rfl,call,setup,rest⟩,?_⟩
    rw [Nat.succ_mul,add_mul,add_comm]
    apply Nat.add_le_add hb
    have le := Nat.mul_le_mul_right (G.projectionCost A) (by omega : ls.length+1 ≤ n)
    rw [Nat.succ_mul] at le
    exact (Nat.add_le_add ha hc).trans le

/-- The projected coordinates written by the COO kernel suffice
to determine the reply, including the selected sparse update. -/
theorem reply_pack [FairRoutine V E] (ps : List (V → V)) {W : Finset V}
    (sub : W ⊆ A) {p q : V → ℝ} (eq : COO.pack A p = COO.pack A q) :
    G.reply P A φ T ps W p = G.reply P A φ T ps W q := by
  apply reply_congr
  intro v h
  simpa [COO.pack] using congrFun eq (A.equivFin ⟨v,sub h⟩)

/-- Each standalone accumulation is available separately. The visit pays for
the combined pruning program and all non-stopped weighted splits. -/
theorem Input.projection_run [FairRoutine V E] {ps : List (V → V)} (g : G.Input b)
    (len : ps.length ≤ b) (pos : 0 < G.weight (last id ps) A)
    (wide : projectionWidth (Fintype.card V) (Fintype.card E) ≤ w)
    (t : Draw V b k) (fair localPrice : ℕ) :
    let T := gameRounds b k
    (∀ Q ∈ levels id ps, Indexed.CompactRun A Q (G.trimSupply A (G.sample ps b k A t)) w) ∧
    ∃ a d c, G.Projections A w (G.policy ps b k A) T (.start A) t a ∧ G.ExtractRuns A b k ps t d ∧
      G.ScanRun ps A w b k t c ∧
      (T+1)*(fair*((b+4)*G.regionSize A+3)+localPrice*G.regionSize A) +
          d + c + a ≤
        G.visitBudget b k fair localPrice A := by
  have game : G.Game (last id ps) A (conductance b) (gameRounds b k) :=
    ⟨pos,(parameters g.pos k).1,by exact_mod_cast gameRounds_ge g.pos k⟩
  obtain ⟨a,run,h⟩ := (game.transition ps).projections game wide _ t
  obtain ⟨d,ex,le⟩ := g.extract_runs game t
  have tree := le.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  obtain ⟨lo,hi⟩ := G.projection_fits A wide
  unfold entryLimit at hi
  obtain ⟨c,splits,scan⟩ := g.scan_run len game lo (by omega) t
  refine ⟨?_,a,d,c,run,ex,splits,Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_left tree _) scan) h⟩
  intro Q _
  apply Indexed.compact_run _ _ _ lo
  omega

end GraphAlgorithms.Congestion.Network

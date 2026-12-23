import Algorithms.Graph.MaxFlow.Theory.Threshold
import Algorithms.Graph.Congestion.Theory.Maximum

/-! A logarithmic sequence of adaptive box-simplex queries. An upper
certificate is always an actual separating cut, so the ratio assumption
bounds the final relative error without assuming positive maximum flow. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex
open Finset
variable {V E I : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype I]
    (G : Network V E) (C : I → Finset V) (s t : V) (ε : ℝ) (T L : ℕ)

structure Bracket (V E : Type) where
  side : Finset V
  threshold : ℝ
  current : E → ℝ

def Invariant (i : ℕ) (z : Bracket V E) :=
  Separates s t z.side ∧ 0 ≤ z.threshold ∧ G.Bounded z.current 1 ∧
    G.net z.current = pair s t (z.threshold/(1+ε/2)) ∧
    G.cut z.side ≤ z.threshold + (∑ e, G.cap e)/2^i

def calls (L Y : ℕ) := L + (Y.log2+1) + 1

variable [DecidableEq E] (query : ℝ → (E → ℝ) × (I × Bool → ℝ))

def update (z : Bracket V E) : Bracket V E :=
  let q := (z.threshold + G.cut z.side)/2
  let (x,y) := query q
  match recover G C s t q (ε/2) T L x y with
  | .inl S => {z with side := S}
  | .inr f => ⟨z.side,q,f⟩

def search (k : ℕ) : Bracket V E :=
  (update G C s t ε T L query)^[k] ⟨{s},0,0⟩

variable {G C s t ε T L query} {K : ℝ} {Y : ℕ}

/-- The threshold stays in range regardless of the answers. This bounds
the exponential arguments on every reachable adaptive query. -/
theorem threshold_le (k : ℕ) :
    (search G C s t ε T L query k).threshold ≤ ∑ e, G.cap e := by
  induction k with
  | zero => exact sum_nonneg fun i _ => G.nonneg i
  | succ k ih =>
    rw [search,Function.iterate_succ_apply']
    let z := search G C s t ε T L query k
    change z.threshold ≤ _ at ih
    change (update G C s t ε T L query z).threshold ≤ _
    unfold update
    dsimp only
    split
    · exact ih
    · dsimp only
      linarith [G.cut_total z.side]

theorem search_spec (ne : s ≠ t) (ctrl : G.Controls C K) (hk : 1 ≤ K) (ratio : G.Ratio L)
    (wide : 4*K ≤ T) (pos : 0 < ε) (hi : ε ≤ 1)
    (oracle : ∀ q, 0 ≤ q → q ≤ (∑ e, G.cap e) → Saddle G C s t q (query q).1 (query q).2 (ε/(12*K))) (k : ℕ) :
    Invariant G s t ε k (search G C s t ε T L query k) := by
  induction k with
  | zero =>
    change Invariant _ _ _ _ 0 ⟨{s},0,0⟩
    exact ⟨⟨mem_singleton_self _,by simpa using ne.symm⟩,le_rfl,
      fun i => by simp [G.nonneg i],by ext; simp [net,pair],by simpa using G.cut_total {s}⟩
  | succ k ih =>
    let z := search G C s t ε T L query k
    change Invariant G s t ε k z at ih
    obtain ⟨sep,nn,bd,net,budget⟩ := ih
    let q := (z.threshold + G.cut z.side)/2
    have nonneg : 0 ≤ q := div_nonneg (add_nonneg nn (G.cut_nonneg _)) (by norm_num)
    have total : z.threshold ≤ ∑ e, G.cap e := threshold_le _
    have gap := oracle q nonneg (by unfold q; linarith [G.cut_total z.side])
    rw [show ε/(12*K) = ε/2/(6*K) by rw [div_div]; ring] at gap
    have result := recover_spec ctrl hk ratio wide nonneg (by positivity) (by linarith) gap
    rw [search,Function.iterate_succ_apply']
    change Invariant G s t ε _ (update G C s t ε T L query z)
    unfold update
    dsimp only
    change Invariant _ _ _ _ _
      (match recover G C s t q (ε/2) T L (query q).1 (query q).2 with
        | .inl S => {z with side := S}
        | .inr f => ⟨z.side,q,f⟩)
    generalize recover G C s t q (ε/2) T L (query q).1 (query q).2 = ans at result ⊢
    rcases ans with S|f
    · refine ⟨result.1,nn,bd,net,?_⟩
      change G.cut S ≤ z.threshold + _
      rw [pow_succ,← div_div]
      have better : G.cut S < q := result.2
      unfold q at better
      linarith
    refine ⟨sep,nonneg,result.1,result.2,?_⟩
    change G.cut z.side ≤ q + _
    rw [pow_succ,← div_div]
    unfold q
    linarith

omit [DecidableEq E] [Fintype V] in
theorem volume_le (ratio : G.Ratio L) (S : Finset V) (nz : 0 < G.cut S) :
    2 * (∑ e, G.cap e) ≤ 2^L * G.cut S := by
  have crossing : ∃ e, G.cross S e ≠ 0 := by
    by_contra! h
    simp [cut,h] at nz
  obtain ⟨e,nonzero⟩ := crossing
  have edge : G.cap e ≤ G.cut S := by
    have a := single_le_sum (s := univ) (f := fun i => |G.cross S i| * G.cap i)
      (fun i _ => mul_nonneg (abs_nonneg _) (G.nonneg i)) (mem_univ e)
    have eq : |G.cross S e| = 1 := by
      rcases G.cross_cases S e with h|h|h <;> simp_all
    rw [eq,one_mul] at a
    exact a
  exact (ratio e).trans (mul_le_mul_of_nonneg_left edge (by positivity))

omit [DecidableEq E] [Fintype V] in
theorem width_le (ratio : G.Ratio L) (pos : 0 < ε) (inv : 1/ε ≤ Y)
    (S : Finset V) (nz : 0 < G.cut S) :
    (∑ e, G.cap e)/2^(calls L Y) ≤ (ε/4)*G.cut S := by
  have vol := volume_le ratio S nz
  have p : (Y:ℝ) ≤ 2^(Y.log2+1) := by exact_mod_cast (Nat.lt_log2_self (n := Y)).le
  have step := (div_le_iff₀ pos).mp (inv.trans p)
  have slack := mul_le_mul_of_nonneg_left step (by positivity : 0 ≤ (2:ℝ)^L * G.cut S)
  rw [calls,pow_succ,pow_add,div_le_iff₀ (by positivity)]
  linarith only [vol,slack]

omit [DecidableEq E] [Fintype V] in
theorem Invariant.approx {z : Bracket V E} (cert : Invariant G s t ε (calls L Y) z)
    (ratio : G.Ratio L) (pos : 0 < ε) (hi : ε ≤ 1) (inv : 1/ε ≤ Y) :
    let value := z.threshold/(1+ε/2)
    Separates s t z.side ∧ G.ApproxMax s t ε value z.current ∧ G.cut z.side ≤ (1+ε)*value := by
  intro value
  obtain ⟨sep,nn,bd,net,width⟩ := cert
  have vn : 0 ≤ value := div_nonneg nn (by positivity)
  have enough : G.cut z.side ≤ (1+ε)*value := by
    rcases (G.cut_nonneg z.side).eq_or_lt with zero|positive
    · rw [← zero]
      exact mul_nonneg (by positivity) vn
    have gap := width_le ratio pos inv z.side positive
    have margin : G.cut z.side - ε/4*G.cut z.side ≤ z.threshold := by linarith
    unfold value
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have bound := mul_le_mul_of_nonneg_left margin (by positivity : 0 ≤ 1+ε)
    have slack := mul_nonneg positive.le (mul_nonneg pos.le (sub_nonneg.mpr hi))
    linarith only [bound,slack]
  exact ⟨sep,⟨vn,bd,net,fun _ h => (value_le_cut sep h).trans enough⟩,enough⟩

/-- The initial graph is the compact solver graph. The bisection needs
L + ⌊log₂ Y⌋ + 2 game calls at additive accuracy ε/(12K). The oracle
need only answer requests at most the total capacity. -/
theorem search_approx (ne : s ≠ t) (ctrl : G.Controls C K) (hk : 1 ≤ K) (ratio : G.Ratio L)
    (wide : 4*K ≤ T) (pos : 0 < ε) (hi : ε ≤ 1) (inv : 1/ε ≤ Y)
    (oracle : ∀ q, 0 ≤ q → q ≤ (∑ e, G.cap e) → Saddle G C s t q (query q).1 (query q).2 (ε/(12*K))) :
    let z := search G C s t ε T L query (calls L Y)
    let value := z.threshold/(1+ε/2)
    Separates s t z.side ∧ G.ApproxMax s t ε value z.current ∧ G.cut z.side ≤ (1+ε)*value := by
  intro z value
  have cert : Invariant G s t ε (calls L Y) z :=
    search_spec ne ctrl hk ratio wide pos hi oracle _
  exact cert.approx ratio pos hi inv

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex

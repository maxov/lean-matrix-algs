/-
Start here. Work.reference requires only the graph assumptions. Work.fast
uses a partition layout and scalar routing for polynomial integer capacities.
The latter includes the operation bound in the explicit block cost model.
-/
import Applications.Cut.Uniform.Complexity.Theory.RunGuarantee
import Applications.Cut.Uniform.Game.Theory.Metered
import Applications.Cut.Uniform.Rounding.Theory.Precision
import Applications.Cut.Uniform.Solver.Theory.RateWalk
noncomputable section
namespace UniformCut.Work

open Sides RealCut Observed CutCertificate
variable {V E I L : Type} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {vs : List V} {es : List E} {src dst : E → V}
  {u : E → ℝ} {t : ℝ} {F : Side ℝ vs}

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
private theorem singleton_size (hn : 2 ≤ vs.length) (den : es.length ≤ vs.length^2) :
    singletonK vs es ≤ ((vs.length ^ 13 : ℕ) : ℝ) := by
  have num {n m : ℕ} (h : 2 ≤ n) (d : m ≤ n^2) : 1 + 2*m^2*n^7 ≤ n^13 := by
    have p : 1 ≤ n^11 := Nat.one_le_pow 11 n (by omega)
    have p2 : 3 ≤ n^2 := by nlinarith
    calc
      _ ≤ 1 + 2*(n^2)^2*n^7 := by gcongr
      _ = 1 + 2*n^11 := by ring
      _ ≤ 3*n^11 := by omega
      _ ≤ n^2*n^11 := Nat.mul_le_mul_right _ p2
      _ = n^13 := by ring
  rw [singletonK, count, count, count_list, count_list]
  exact_mod_cast num hn den

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem single_scale (n : 2 ≤ vs.length) : bits vs.length ≤ vs.length ^ 13 := by
  have b : bits vs.length ≤ vs.length := by
    have pl := Nat.log2_self_le (show vs.length ≠ 0 by omega)
    have := Nat.lt_two_pow_self (n:=vs.length.log2)
    unfold bits
    omega
  exact b.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < vs.length) (by decide : 1 ≤ 13))

/-- A complete probabilistic reference theorem with no congestion oracle.
    The controller uses a polynomial call allowance. Its mathematical
    action on every tape is witnessed by Observed.Program. -/
theorem reference (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    (density : es.length ≤ vs.length^2) (c : ℕ) :
    ∃ t F, Clipping.Certificate vs es src dst u t F ∧
      limit es vs (singletonK vs es) ≤ 5 * vs.length^39 ∧
      CertifiedRun G u t F vs (singleton vs n) (singletonK vs es)
        (precision vs.length 13 c) c := by
  have ne : vs ≠ [] := List.length_pos_iff.mp (by omega)
  obtain ⟨t,F,cert,_⟩ := reference_game G n conn hu density
  have more := single_scale n
  have size : (tests es vs).length ≤ es.length + vs.length * (vs.length^13) := by
    simp only [tests, List.length_append, List.length_map]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ ((bits_pos _).trans_le more)) _
  have hK := singletonK_ge vs es
  have count := limit_bound es vs hK (singleton_size n density) ne size density more
  refine ⟨t,F,cert,?_,run_bound G n conn hu cert vs (singleton vs n) (singletonK vs es)
    ne G.allV hK (singleton_cover G n conn cert) (vs.length^13) 13 c
      (Nat.pow_le_pow_left (width vs.length).le 13) count⟩
  rwa [← pow_mul] at count

variable [DecidableEq I]

/-- The cost inequality applies to every list of frames within the call
    limit, including early stops and timeouts. Setup covers preprocessing
    and test construction. The per-solve budget covers one SDD call. -/
def CostBound (vs : List V) (es : List E) (src dst : E → V) (u : E → ℝ)
    (is : List I) (ls : List L) (owner : L → V → Option I) (K : ℝ) (d c : ℕ) : Prop :=
  ∀ setup sdd : ℕ, setup ≤ (vs.length + es.length) * bits vs.length ^ d →
    sdd ≤ (vs.length + es.length) * bits vs.length ^ d →
    ∀ frames : List (Metered.Frame V E I vs.length d c),
      frames.length ≤ limit es is K →
      let spent := Metered.bill vs es src dst is ls owner u K d c setup sdd frames
      spent.1 ≤ 400 * (3*d+c+4) * (bits vs.length ^ d)^4 ∧
      spent.2 ≤ 10000 * (3*d+c+4)^2 * (vs.length + es.length) * (bits vs.length ^ d)^5

/-- The quality in the game is doubled by rounding the capacities for the
    routing primitive. The final guarantee is at the original capacities. -/
theorem fast (G : Graph vs es src dst) (n : 2 ≤ vs.length)
    (conn : Network.Connected es src dst) (hu : ∀ e, 0 < u e)
    (cert : Clipping.Certificate vs es src dst u t F)
    (is : List I) (test : I → Side ℝ vs) (K : ℝ) (ne : is ≠ []) (hK : 1 ≤ K)
    (ls : List L) (owner : L → V → Option I) (lay : SparseTests.Layout vs is test ls owner)
    (route : Routing.Routes vs es
      (fun e => Rates.natR (Routing.integerCapacity vs es t u e)) src dst test K)
    (d c : ℕ) (hd : 1 ≤ d) (top : 2*K ≤ ((bits vs.length ^ d : ℕ) : ℝ))
    (levels : ls.length ≤ bits vs.length ^ d) :
    let P := bits vs.length ^ d
    let r := precision vs.length d c
    limit es is (2*K) ≤ 5*P^3 ∧
    CertifiedRun G u t F is test (2*K) r c ∧
    CostBound vs es src dst (Clipping.clip vs es t u) is ls owner (2*K) d c := by
  have den := cert.length_bound
  have k : 1 ≤ 2*K := by linarith
  have calls := layout_limit G lay hd den ne k top levels
  have cov := Routing.clipped G conn cert is ne lay.allI (show 0 ≤ K by linarith) route
  refine ⟨calls,run_bound G n conn hu cert is test (2*K) ne lay.allI k cov _ d c
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=bits vs.length)).le d) calls,?_⟩
  intro setup sdd hsetup hsdd frames len
  exact Metered.near_linear G lay _ _ d c hd n den ne k top levels setup sdd hsetup hsdd frames len

end UniformCut.Work

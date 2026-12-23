import Applications.Cut.Uniform.Game.Theory.Metered
import Applications.Cut.Uniform.Solver.RateCall

/-! Compute the numerical inputs of a turn from its sparse ownership
layout, incumbent and weights. The pricing pass is the one in Metered. -/
noncomputable section
namespace UniformCut.RAM.PricedState
open MatrixAlgorithms GraphAlgorithms.Elim Conditioning RealCut CutCertificate Sides SparseTests
variable {n m k p : ℕ} {I L T : Type} [DecidableEq I]
  (G : GraphAlgorithms.Graph n m) (edges : ∀ e, G.src e ≠ G.dst e)
  (is : List I) (test : I → Side ℝ (List.finRange n))
  (ls : List L) (owner : L → Fin n → Option I) (t : ℝ)
local notation "vs" => List.finRange n
local notation "es" => List.finRange m

abbrev State (n m : ℕ) (I T : Type) := Tape.State (List.finRange n) (Fin m ⊕ I) T

variable (s : State n m I T)

def shares := Weights.normalize (tests es is) s.w

def prices : Vec m :=
  let xs := entries es G.src G.dst ls owner
  let u := Clipping.clip vs es t G.weight
  (Metered.pricePass xs (capacities xs u).1 u (uniform es) (shares is s)).1

def scaled : Vec m :=
  let u := Clipping.clip vs es t G.weight
  fun e => 2 * factor vs * u e / value vs es u G.src G.dst s.X

def degree : Vec n := fun i =>
  total vs (Ground.adj es G.src G.dst (prices G is ls owner t s) i) / 2

def weights := raw vs (scaled G t s) (prices G is ls owner t s)

def system (nn : ∀ e, 0 ≤ weights G is ls owner t s e) : GraphAlgorithms.Graph n m :=
  ⟨G.src,G.dst,weights G is ls owner t s,nn⟩

def Valid (nn : ∀ e, 0 ≤ weights G is ls owner t s e) (p j w : ℕ) (u : RateLoop.Supply n m k) :=
  RateLoop.Certified G edges t s.X (tests es is)
    (Persistent.tests vs es G.src G.dst (Clipping.clip vs es t G.weight) test)
    s.w (shares is s) (prices G is ls owner t s) (scaled G t s) (degree G is ls owner t s)
    (system G is ls owner t s nn) p j w u

theorem turn {F : Side ℝ vs} (hn : 2 ≤ n) (conn : Network.Connected es G.src G.dst)
    (cert : Clipping.Certificate vs es G.src G.dst G.weight t F)
    (lay : Layout vs is test ls owner)
    (B : Incidence.Sampler) (j w : ℕ) (room : Work.bits n ≤ p) (hk : 0 < k)
    (wide : Cslib.WordRAM.logWidth 12 (Incidence.Machine.scale n m (logCopies n k)
      (solverBits p j)) ≤ w) :
    ∃ nn : ∀ e, 0 ≤ weights G is ls owner t s e,
      (RateLoop.trial (system G is ls owner t s nn) edges (degree G is ls owner t s) B p j w k).mean
        (fun u => SC.miss (Valid G edges is test ls owner t s nn p j w u)) ≤
          (RateLoop.rounds n + 1 : ℝ) * (4 / (k:ℝ)) := by
  let g := graph G edges
  have hu := Clipping.positive cert
  obtain ⟨qp,qu⟩ := Persistent.test_laws g conn hu test
  have ne : tests es is ≠ [] := by
    have hm := Clipping.edges cert
    simp only [count,count_list,List.length_finRange] at hm
    have : 1 ≤ m := by exact_mod_cast hm
    apply List.length_pos_iff.mp
    simp only [tests,List.length_append,List.length_map,List.length_finRange]
    omega
  have norm (i) : s.w i = total (tests es is) s.w * shares is s i := by
    unfold shares Weights.normalize
    rw [← mul_assoc,mul_inv_cancel₀ (Weights.positive_sum ne s.positive).ne',one_mul]
  have scale (e) : value vs es (Clipping.clip vs es t G.weight) G.src G.dst s.X *
      scaled G t s e = 2 * factor vs * Clipping.clip vs es t G.weight e :=
    mul_div_cancel₀ _ (value_pos g conn hu s.X).ne'
  have deg (i) : total vs (Ground.adj es G.src G.dst (prices G is ls owner t s) i) =
      2 * degree G is ls owner t s i := by unfold degree; ring
  exact RateLoop.call G edges hn conn cert ne s.positive qp qu norm
    (Metered.price_spec g lay _ (uniform es) (shares is s)) scale deg B j w room hk wide

end UniformCut.RAM.PricedState

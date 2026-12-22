import Algorithms.Graph.FairFlow.Theory.Ratios
import Algorithms.Graph.Congestion.Theory.Estimate

/-! Run the fair solver on the compact instance with the tests
obtained from the preceding levels. Check a candidate by finite sums
and comparisons, including a direct check of conservation. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset MatrixAlgorithms.Order
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  (G : Network V E) (s t : V) (a : ℝ) (S : Finset V) (f : E → ℝ)

omit [Fintype V] in
theorem sent_eq {q : ℝ} (h : Separates s t S) (eq : G.net f = pair s t q) :
    G.sent S f = q := by
  rw [sent,← net_sum,eq,pair_sum,ite_eq_left h.1,ite_eq_right h.2,sub_zero]

def accepts : Bool :=
  decide (s ∈ S ∧ t ∉ S ∧ (∀ i, |f i| ≤ 1 * G.cap i) ∧
    (∀ v, G.net f v = pair s t (G.sent S f) v) ∧
    ∀ i, |G.cross S i| * G.cap i ≤ a * (G.cross S i * f i))

theorem accepts_iff : G.accepts s t a S f = true ↔ G.Fair s t a S f := by
  rw [accepts,decide_eq_true_eq]
  constructor
  · rintro ⟨p,q,r,u,v⟩
    exact ⟨⟨p,q⟩,r,⟨_,funext u⟩,v⟩
  intro h
  obtain ⟨q,eq⟩ := h.conserves
  exact ⟨h.sep.1,h.sep.2,h.feasible,by rw [G.sent_eq s t S f h.sep eq,eq]; simp,h.across⟩

variable [DecidableEq E] (b : ℕ) (ps : List (V → V)) (U : Finset V)
  (c : Option Bool → V → ℝ) (nn : ∀ i v, v ∈ U → 0 ≤ c i v)

def qualityLimit (b : ℕ) := 2^130*b^12
def inverseLimit (b : ℕ) := 2^38*b^4

def propose :=
  let H := G.compact U c nn
  let F := family U (levels id ps)
  H.fairAlgorithm (fun i : ↥F => i.val) (hub U source) (hub U sink)
    (capacityBits b) (qualityLimit b) (inverseLimit b)

def candidate :=
  let z := G.propose b ps U c nn
  (z.1.image Subtype.val,(G.attach U c nn).pad z.2)

/-- Total extension to the unrestricted interface, including requests
for exact solutions. The reference branch is unreachable on the event
certified by `Input.computed`. -/
@[instance_reducible] def computedRoutine : FairRoutine V E where
  solve G ps U c nn a lo hi :=
    let z := G.propose b ps U c nn
    if h : (G.compact U c nn).accepts (hub U source) (hub U sink) a z.1 z.2 then
      ⟨(z.1.image Subtype.val,(G.attach U c nn).pad z.2),
        Fair.pad (h := G.attach_supported U c nn) ((accepts_iff ..).mp h)⟩
    else referenceRoutine.solve G ps U c nn a lo hi

def ComputedCall : Prop :=
  let z := G.propose b ps U c nn
  (G.compact U c nn).accepts (hub U source) (hub U sink) a z.1 z.2 = true ∧
  ∀ (lo : 1 ≤ a) (hi : a ≤ 2),
    ((computedRoutine b).solve G ps U c nn a lo hi).val = G.candidate b ps U c nn

variable {G a b ps U c nn} {ε : ℝ} {N : ℕ}

theorem Controls.scheduledFair {I : Type} [Fintype I] {C : I → Finset V} {s t : V}
    (h : G.Controls C (oracleQuality b (confidence b b))) (ne : s ≠ t)
    (pos : 0 < b) (ratio : G.Ratio (capacityBits b))
    (he : 0 < ε) (sm : ε ≤ 1) (inv : 1/ε ≤ inverseLimit b) :
    let z := G.fairAlgorithm C s t (capacityBits b) (qualityLimit b) (inverseLimit b)
    G.Fair s t (1+ε) z.1 z.2 := by
  have xp : 0 < qualityLimit b := by unfold qualityLimit; positivity
  have yp : 0 < inverseLimit b := by unfold inverseLimit; positivity
  have qual : oracleQuality b (confidence b b) ≤ qualityLimit b := by
    simpa only [qualityLimit,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      (oracle_parameters pos).1
  exact h.fairAlgorithm ne ratio xp qual yp he sm inv

theorem Ready.candidate (h : G.Ready U c nn ps (oracleQuality b (confidence b b)) N)
    (pos : 0 < b) (ratio : (G.compact U c nn).Ratio (capacityBits b))
    (he : 0 < ε) (sm : ε ≤ 1) (inv : 1/ε ≤ inverseLimit b) :
    G.ComputedCall (1+ε) b ps U c nn := by
  have ne : hub U source ≠ hub U sink := by simp [hub,source,sink]
  have ok := h.compact_family.controls.scheduledFair ne pos ratio he sm inv
  let z := G.propose b ps U c nn
  have good : (G.compact U c nn).accepts (hub U source) (hub U sink) (1+ε) z.1 z.2 :=
    (accepts_iff ..).mpr ok
  refine ⟨good,?_⟩
  intro lo hi
  simp only [computedRoutine]
  rw [dite_eq_left good]
  rfl


def ComputedVisit (G : Network V E) (b : ℕ) (ps : List (V → V)) (A : Finset V) :=
  let φ := conductance b
  let ε := tolerance (gameRounds b (confidence b b))
  let P := last id ps
  (∀ W L nn, G.ComputedCall (1+ε) b ps A (G.gameSpokes P A W L ε φ) nn) ∧
    (∀ R, let T := G.pruned ps b A R
          ∀ nn, G.ComputedCall (3/2) b ps (A \ T) (G.trimSpokes P A T (1/(4*2)) φ (φ/16)) nn)

theorem Equipped.computed (h : G.Equipped b (confidence b b) ps U) (g : G.Input b) :
    G.ComputedVisit b ps U := by
  have bp := g.pos
  constructor
  · intro W L nn
    obtain ⟨_,ready⟩ := h.2.1 W L
    obtain ⟨he,sm⟩ := game_accuracy bp (confidence b b)
    apply ready.candidate bp (g.game_ratio _ _ _ _ nn) he sm
    simpa only [inverseLimit,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      (oracle_parameters bp).2
  intro R T nn
  obtain ⟨_,ready⟩ := h.2.2 R
  rw [show (3:ℝ)/2 = 1+1/2 by norm_num]
  apply ready.candidate bp (g.trim_ratio _ _ T nn) (by norm_num) (by norm_num)
  have inv : 2 ≤ inverseLimit b :=
    (show 2 ≤ 2^38 by decide).trans (Nat.le_mul_of_pos_right _ (by positivity))
  rw [one_div_one_div]
  exact_mod_cast inv

end GraphAlgorithms.Congestion.Network

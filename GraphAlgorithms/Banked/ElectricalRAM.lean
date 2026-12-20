import GraphAlgorithms.ElectricalLoad
import GraphAlgorithms.Banked.Cut

/-! From an exact shifted solve to a voltage, signed flow and escape mass.
A solver can retain graph-dependent state between queries. Initial setup
and every call have separate budgets. -/
namespace RealRAM.Electrical
open Matrix
open GraphAlgorithms.Electrical
noncomputable section

/-- The solver owns its preprocessing data. The caller may update the RHS
and the two measurement banks. The output must solve the shifted system
for every RHS, with no restriction on scratch memory. -/
structure ShiftedSolver where
  setup : Extended 0
  call : Extended 0
  setupCost : ℕ → ℕ → ℕ
  callCost : ℕ → ℕ → ℕ
  ready : ∀ {n m}, Graph n m → Assertion
  stable : ∀ {n m} {G : Graph n m} {s t a},
    ready G s → ScalarFrame a s t → (a = 5 ∨ a = 7 ∨ a = 8) → ready G t
  setup_spec : ∀ {n m} (G : Graph n m) (x : Vec n),
    Hoare setup (fun s => G.Stored s ∧ Holds 5 x s)
      (fun s => G.Stored s ∧ Holds 5 x s ∧ ready G s) (setupCost n m)
  call_spec : ∀ {n m} (G : Graph n m) (x : Vec n),
    Hoare call (fun s => G.Stored s ∧ Holds 5 x s ∧ ready G s)
      (fun t => G.Stored t ∧ Holds 5 x t ∧ ready G t ∧
        ∃ y, Holds 6 y t ∧ (1 + G.lap) *ᵥ y = x) (callCost n m)

variable {n m : ℕ} (D : ShiftedSolver) (G : Graph n m) (S : Finset (Fin n))

structure Measured (t : Memory) : Prop where
  graph : G.Stored t
  rhs : Holds 5 (Cut.indicator S) t
  ready : D.ready G t
  voltage : Holds 6 (P G *ᵥ Cut.indicator S) t
  flow : Holds 7 (current G S) t
  mass : t.scalar 8 0 = outflow G S (current G S)

theorem Measured.escape_prob {t : Memory} (h : Measured D G S t) :
    t.scalar 8 0 = ∑ i ∈ S, ∑ j ∈ Sᶜ, P G i j :=
  h.mass.trans (escape G S)

def term : ScalarExpr 1 true := .mul (.load 5 idx) (.sub (.load 5 idx) (.load 6 idx))

def response := D.call ;; tabulate (header 1) 7 (Graph.current 6) ;; reduceSum (header 0) 8 term

def responseCost (n m : ℕ) := D.callCost n m + ((3 + m*14) + (3 + (3 + n*15)))

theorem response_spec :
    Hoare (response D) (fun s => G.Stored s ∧ Holds 5 (Cut.indicator S) s ∧ D.ready G s)
      (Measured D G S) (responseCost D n m) := by
  apply (D.call_spec G (Cut.indicator S)).bind
  rintro s ⟨g, x, r, y, hy, eq⟩
  rw [unique G eq] at hy
  apply (tabulate_spec emptyEnv s (header 1) 7 (Graph.current 6) (current G S) g.edges
    (fun i _ f _ => Graph.current_eval (g.keep f (by decide)) (f.keep (by decide) hy) i)).bind
  rintro u ⟨f, j⟩
  have gu := g.keep f (by decide)
  have xu := f.keep (by decide) x
  have yu := f.keep (by decide) hy
  have ru := D.stable r f (by decide)
  let value := fun i => Cut.indicator S i * ((Cut.indicator S - P G *ᵥ Cut.indicator S) i)
  apply (reduce_spec u (header 0) 8 term value ?_ ?_).post
  · rintro t ⟨k, v⟩
    refine ⟨gu.keep k (by decide), k.keep (by decide) xu, D.stable ru k (by decide),
      k.keep (by decide) yu, k.keep (by decide) j, ?_⟩
    rw [outflow, divergence, ← indicator_dot]
    exact v
  · intro t k
    exact (gu.keep k (by decide)).vertices
  intro i t k
  change t.scalar 5 i * (t.scalar 5 i - t.scalar 6 i) = _
  rw [k.keep (by decide) xu i, k.keep (by decide) yu i]
  rfl

def program := D.setup ;; response D

theorem program_spec :
    Hoare (program D) (fun s => G.Stored s ∧ Holds 5 (Cut.indicator S) s)
      (Measured D G S) (D.setupCost n m + responseCost D n m) :=
  (D.setup_spec G (Cut.indicator S)).seq (response_spec D G S)

theorem response_cost (n m : ℕ) :
    responseCost D n m = D.callCost n m + 14*m + 15*n + 9 := by
  unfold responseCost
  ring

end
end RealRAM.Electrical

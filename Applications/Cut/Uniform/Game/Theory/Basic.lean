/- The price game with noisy estimates and both types of tests. -/
import Applications.Cut.Uniform.Network.Theory.Current
import Applications.Cut.Uniform.Weights.Theory.Trace
import Applications.Cut.Uniform.Weights.Theory.Pricing
namespace UniformCut.Game
open Std Lean.Grind CutCertificate Pricing
variable {R V T E I : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] [DecidableLE R]

/-- The forward equations on fast rounds. Base prices can be uniform. -/
structure Run (ts : List T) (es : List E) (js : List I)
    (K : R) (L : R → R) (q : I → E → R)
    (p : T → I → R) (base : E → R) (lam load r : T → E → R) : Prop where
  rounds : 0 < total ts (fun _ => (1:R))
  enough : K*K * L (total js (fun _ => (1:R))) ≤ total ts (fun _ => (1:R))
  allT : ∀ t, t ∈ ts
  allJ : ∀ j, j ∈ js
  someJ : js ≠ []
  basePos : ∀ e, 0 ≤ base e
  baseOne : total es base = 1
  prices : ∀ t e, 2*lam t e = base e + total js (fun j => p t j * q j e)
  positive : ∀ t e, 0 ≤ load t e
  low : ∀ t e, load t e ≤ 2*r t e+2
  high : ∀ t e, r t e ≤ 2*load t e+1
  update : Weights.Trace js K
    (fun t => score es q (fun e => sketch (r t e))) p ts (fun _ => 1)

theorem capped (ts : List T) (es : List E) (js : List I)
    (K : R) (L : R → R) (q : I → E → R) (p : T → I → R)
    (base : E → R) (lam load r : T → E → R)
    (laws : Weights.LogLaws L) (hK : 1 ≤ K)
    (qp : ∀ j e, 0 ≤ q j e) (qu : ∀ j, total es (q j) = 1)
    (run : Run ts es js K L q p base lam load r)
    (moment : ∀ t, total es (fun e => lam t e * (load t e * load t e)) ≤ 1) :
    ∀ j, total ts (fun t => cap K (score es q (fun e => load t e * load t e) j))
        ≤ 258 * total ts (fun _ => (1:R)) := by
  let Q := fun t => score es q (fun e => load t e * load t e)
  let est := fun t => score es q (fun e => sketch (r t e))
  have pair : ∀ t j, 0 ≤ Q t j ∧ Q t j ≤ est t j :=
    fun t => score_pair es q (load t) (r t) qp (run.positive t) (run.low t) (run.high t)
  have nn : ∀ t j, 0 ≤ est t j := by
    intro t j
    exact Std.IsPreorder.le_trans _ _ _ (pair t j).1 (pair t j).2
  have dist := Weights.distribution ts js K est p hK run.someJ nn run.update
  refine Weights.regret ts js K Q est p L laws hK run.allJ
    (fun t j => (pair t j).1) (fun t j => (pair t j).2) run.update ?_ run.enough
  intro t
  obtain ⟨pp, pu⟩ := dist t (run.allT t)
  obtain ⟨unit, pos, floor⟩ := half_price es js q (p t) base (lam t) run.basePos run.baseOne
    qp qu (fun j => Preorder.le_of_lt (pp j)) pu (run.prices t)
  exact average es js q (p t) (lam t) (load t) (r t) unit pos floor
    (moment t) (run.positive t) (run.low t) (run.high t)

variable [DecidableEq E]

def tests (test : I → Cut V R) (share : Cut V R → E → R) : E ⊕ I → E → R
  | .inl a => fun e => if a = e then 1 else 0
  | .inr i => share (test i)

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] [DecidableLE R] in
theorem point (es : List E) (f : E → R) (a : E) (nd : es.Nodup) :
    total es (fun e => (if a = e then (1:R) else 0) * f e) =
      if a ∈ es then f a else 0 := by
  induction es with
  | nil => simp only [total, List.not_mem_nil, ite_false]
  | cons e es ih =>
    have nd' := List.nodup_cons.mp nd
    simp only [total, ih nd'.2, List.mem_cons]
    by_cases h : a = e
    · subst e
      simp only [nd'.1, ite_true, ite_false, true_or, Semiring.one_mul, Semiring.add_zero]
    · simp only [h, false_or, ite_false, Semiring.zero_mul]; grind

/-- Adding the individual edge tests to a family of cut laws preserves
nonnegativity and unit mass for every test. -/
theorem test_laws (es : List E) (test : I → Cut V R) (share : Cut V R → E → R)
    {c : E → R} {div : (E → R) → V → R} (allE : ∀ e, e ∈ es) (nd : es.Nodup)
    (law : ∀ i, Current.CutLaw es (test i) c (share (test i)) div) :
    (∀ k e, 0 ≤ tests test share k e) ∧ (∀ k, total es (tests test share k) = 1) := by
  have qpos : ∀ k e, 0 ≤ tests test share k e := by
    intro k e
    cases k with
    | inl a => simp only [tests]; split <;> grind
    | inr i => exact (law i).nonneg e
  have qu : ∀ k, total es (tests test share k) = 1 := by
    intro k
    cases k with
    | inl a =>
      have h := point es (fun _ => (1:R)) a nd
      simpa only [tests, Semiring.mul_one, ite_eq_left (allE a)] using h
    | inr i => exact (law i).unit
  exact ⟨qpos,qu⟩

/-- Outer theorem. The oracle hypotheses refer only to individual calls. -/
theorem bound (vs : List V) (ts : List T) (es : List E) (js : List (E ⊕ I))
    (target : Cut V R) (test : I → Cut V R) (K H A phi : R)
    (c : E → R) (share : Cut V R → E → R) (div : (E → R) → V → R)
    (j : T → E → R) (L : R → R) (p : T → E ⊕ I → R)
    (base : E → R) (lam load r : T → E → R)
    (laws : Weights.LogLaws L) (hK : 1 ≤ K) (scale : 0 ≤ 16 * A * phi)
    (allE : ∀ e, e ∈ es) (nd : es.Nodup)
    (cover : Covers vs target test K)
    (graph : Current.Flux vs es target test c share div)
    (run : Run ts es js K L (tests test share) p base lam load r)
    (moment : ∀ t, total es (fun e => lam t e * (load t e * load t e)) ≤ 1)
    (edge : ∀ t e, mag (j t e) ≤ c e * load t e)
    (small : ∀ t i, mag ((test i).eval (div (j t))) ≤ 1)
    (fast : ∀ t, H ≤ 16 * A * phi * target.eval (div (j t))) :
    H ≤ 8528 * A * phi := by
  obtain ⟨qpos,qu⟩ := test_laws es test share allE nd graph.testLaw
  have reg := capped ts es js K L _ p base lam load r laws hK qpos qu run moment
  refine Current.result vs ts es target test K H A phi c share div j load run.rounds hK
    scale cover graph run.positive edge small fast (fun i => reg (.inr i)) ?_
  intro e
  have id : ∀ t, score es (tests test share)
      (fun a => load t a * load t a) (.inl e) = load t e * load t e := by
    intro t
    exact (point es (fun a => load t a * load t a) e nd).trans (ite_eq_left (allE e))
  simpa only [id] using reg (.inl e)

end UniformCut.Game

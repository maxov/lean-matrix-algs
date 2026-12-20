import GraphAlgorithms.Banked.IncidenceAlgorithm
import UniformCut.CheckedTrial

/-! A typed interface to the complete sampled run. The relation exposes
the verdict on every input and the accuracy implication for a good tape. -/
namespace UniformCut.RAM
noncomputable section
open RealRAM GraphAlgorithms.Elim MatrixAlgorithms.SparseFactor
variable {n m r : ℕ}

abbrev Request (n m r : ℕ) := Incidence.Problem n m r × ℝ

def requests (n m r : ℕ) : Layout (Request n m r) where
  holds a := checkInput a.1.G a.1.d a.1.rhs a.1.p r a.2 a.1.w
  total a := checkInput_exists a.1.G a.1.d a.1.rhs a.1.p r a.2 a.1.w
  unique a b s h g := Prod.ext
    ((Incidence.problems n m r).unique a.1 b.1 s h.1 g.1) (h.2.symm.trans g.2)

def answers (n : ℕ) : Layout (Vec n × Bool) where
  holds a s := Holds 6 a.1 s ∧ (a.2 = true ↔ accepts s)
  total := by
    rintro ⟨v,b⟩
    refine ⟨⟨fun _ _ => if b then 1 else 0,fun _ => pad v⟩,pad_val v,?_⟩
    cases b <;> simp [accepts]
  unique := by
    rintro ⟨x,b⟩ ⟨y,c⟩ s ⟨hx,hb⟩ ⟨hy,hc⟩
    refine Prod.ext (Holds.unique _ _ s hx hy) ?_
    exact Bool.eq_iff_iff.mpr (hb.trans hc.symm)

def certifies (hr : 0 < r) (a : Request n m r) (out : Vec n × Bool) :=
  let u := a.1
  (out.2 = true ↔ Pass u.G u.d u.rhs out.1 a.2) ∧
  ∀ {L D W}, SDD.Bounds u.d u.G.weight L D W →
    Accurate (system u.G u.d) (u.result hr) →
      SDD.Approx (List.finRange n) (List.finRange m) u.G.src u.G.dst u.d u.G.weight
        u.rhs out.1 ((2:ℝ)^u.p)⁻¹

def checkedCost (hr : 0 < r) (a : Request n m r) :=
  bill n m r a.1.p (a.1.result hr) + checkTime n m

def checkedImplementation (n m : ℕ) (hr : 0 < r) :
    Realization (requests n m r) (answers n) (certifies hr) true where
  time := checkedCost hr
  writes := checkedSolve.writes
  impl := {
    program := checkedSolve
    correct := by
      classical
      rintro ⟨u,τ⟩ s h
      have src : checkInput u.G u.d u.rhs u.p r τ u.w s := h
      obtain ⟨⟨_,y,out,ok⟩,cost⟩ := verdict u.G u.pos hr u.w s src
      let t := (RealRAM.run checkedSolve emptyEnv s).value
      have bit : decide (accepts t) = true ↔ accepts t := decide_eq_true_iff
      refine ⟨⟨checkedSolve.frame _ _,(y,decide (accepts t)),⟨bit.trans ok,?_⟩,out,bit⟩,cost⟩
      intro L D W box good
      have solve := solves_of_accurate u.G box hr u.p _ u.w good le_rfl
      obtain ⟨⟨inp,z,hz,approx⟩,_⟩ := solve u.rhs s src.1
      obtain ⟨⟨_,keep,_⟩,_⟩ := check_spec inp hz (threshold src.2) _ rfl
      exact (Holds.unique _ _ t keep out) ▸ approx }

theorem checked_within (n m : ℕ) (hr : 0 < r) :
    ComputableWithin (requests n m r) (answers n) (certifies hr) (checkedCost hr) true :=
  (checkedImplementation n m hr).impl.computable

end
end UniformCut.RAM

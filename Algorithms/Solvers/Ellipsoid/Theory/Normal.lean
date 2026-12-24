module

public import Algorithms.Solvers.Ellipsoid.Theory.Run

/-! Separation by searching over unit-ball directions. An optimizer
reports an approximate maximizer or an empty inner region. Only the
final normal is scaled to have maximum absolute coordinate one. -/
@[expose] public section
namespace MatrixAlgorithms.Ellipsoid
variable {d : ℕ}

def normalOracle (opt : Oracle d) (δ : ℚ) (y : Fin d → ℚ) : Oracle d := fun v =>
  if 1 < v ⬝ᵥ v then some v else
  match opt v with
  | none => none
  | some z => if 2*δ ≤ v ⬝ᵥ (y-z) then none else some (z-y)

def maximum (v : Fin d → ℚ) := (List.ofFn fun i => |v i|).foldl max 0

def normalize (v : Fin d → ℚ) : Fin d → ℚ :=
  let a := maximum v
  if a = 0 then fun _ => 1 else fun i => v i / a

def separate (opt : Oracle d) (δ : ℚ) (N : ℕ) : Oracle d := fun y =>
  (solve (normalOracle opt δ y) 1 N).map normalize

def UnitNormal (v : Fin d → ℚ) :=
  (∀ i, |v i| ≤ 1) ∧ ∃ i, |v i| = 1

private theorem max_spec (l : List ℚ) (a : ℚ) :
    let b := l.foldl max a
    a ≤ b ∧ (∀ x ∈ l, x ≤ b) ∧ (b = a ∨ b ∈ l) := by
  induction l generalizing a with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨le,all,hit⟩ := ih (max a y)
    refine ⟨(le_max_left a y).trans le,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|mem
      · exact (le_max_right a x).trans le
      · exact all x mem
    · rw [List.foldl_cons]
      rcases hit with h|h
      · rw [h]
        rcases max_choice a y with eq|eq
        · exact Or.inl eq
        · exact Or.inr (List.mem_cons.mpr (Or.inl eq))
      · exact Or.inr (List.mem_cons_of_mem y h)

theorem maximum_spec (v : Fin d → ℚ) :
    0 ≤ maximum v ∧ (∀ i, |v i| ≤ maximum v) ∧
      (maximum v = 0 ∨ ∃ i, |v i| = maximum v) := by
  obtain ⟨p,all,hit⟩ := max_spec (List.ofFn fun i => |v i|) 0
  refine ⟨p,fun i => all _ (List.mem_ofFn.mpr ⟨i,rfl⟩),hit.imp_right ?_⟩
  intro h
  exact List.mem_ofFn.mp h

theorem normalize_unit (hd : 0 < d) (v : Fin d → ℚ) : UnitNormal (normalize v) := by
  obtain ⟨p,all,hit⟩ := maximum_spec v
  by_cases h : maximum v = 0
  · exact ⟨fun i => by simp [normalize,h],⟨0,hd⟩,by simp [normalize,h]⟩
  obtain ⟨i,hi⟩ := hit.resolve_left h
  have pos := lt_of_le_of_ne p (Ne.symm h)
  refine ⟨fun j => ?_,i,?_⟩
  · simpa [normalize,h,abs_div,abs_of_pos pos,div_le_iff₀ pos] using all j
  · simp only [normalize,ite_eq_right h,abs_div,hi,abs_of_pos pos,div_self h]

end MatrixAlgorithms.Ellipsoid

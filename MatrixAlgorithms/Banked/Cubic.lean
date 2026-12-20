import MatrixAlgorithms.Banked.Inverse
import RealRAM.Layouts

namespace RealRAM.Dense
open Matrix Filter
noncomputable section

structure Square where
  n : ℕ
  A : Mat n n

def squareRep (a : BankId) : Rep Square := fun d s =>
  s.nat 0 0 = d.n ∧ s.nat 0 1 = d.n ∧ Holds a (flat d.A) s

theorem square_unique (a : BankId) : Unambiguous (squareRep a) := by
  rintro ⟨n, A⟩ ⟨m, B⟩ s ⟨hn, _, ha⟩ ⟨hm, _, hb⟩
  have e : n = m := hn.symm.trans hm
  cases e
  have eq : A = B := Matrix.ext fun i j => (cell ha i j).symm.trans (cell hb i j)
  cases eq
  rfl

/-- The proof of nonsingularity is a precondition. It has no machine cells. -/
structure Regular extends Square where
  inv : IsUnit A.det

def squareLayout (b : ℕ) : Layout Square :=
  ⟨squareRep b, fun d => ⟨⟨fun _ _ => d.n, fun _ => pad (flat d.A)⟩, rfl, rfl, pad_val _⟩,
    square_unique b⟩

def regularLayout : Layout Regular where
  holds d := squareRep 1 d.toSquare
  total d := (squareLayout 1).total d.toSquare
  unique := by
    rintro ⟨a,h⟩ ⟨b,k⟩ s ha hb
    have eq := square_unique 1 a b s ha hb
    subst b
    rfl

def inverseAlgorithm : Algorithm regularLayout (squareLayout 2)
    (GraphOf fun d => ⟨d.n, d.A⁻¹⟩) (fun d => invTime d.n) inverse.writes true := by
  apply Algorithm.ofHoare
  intro d
  apply liftHoare
  rintro s ⟨hm, hn, ha⟩
  let b : Vec d.n := fun i => s.scalar 5 i
  apply (inverse_spec d.inv b).weaken _ _ le_rfl
  · rintro t ht
    subst t
    exact ⟨hm, hn, ha, fun _ => rfl⟩
  exact fun _ h => ⟨h.1.rows, h.1.cols, h.2⟩

theorem inverse_time : ComputableWithin regularLayout (squareLayout 2)
    (GraphOf fun d => ⟨d.n, d.A⁻¹⟩) (fun d => invTime d.n) true := inverseAlgorithm.computable

structure RHS extends Regular where
  b : Vec n

def rhsLayout : Layout RHS where
  holds d := Input d.A d.b
  total d := by
    refine ⟨⟨fun _ _ => d.n, fun a => if a = 1 then pad (flat d.A) else pad d.b⟩,
      rfl, rfl, fun i => ?_, fun i => ?_⟩ <;> simp
  unique := by
    rintro ⟨a,b⟩ ⟨u,v⟩ s h k
    have eq := regularLayout.unique a u s ⟨h.rows,h.cols,h.mat⟩ ⟨k.rows,k.cols,k.mat⟩
    subst u
    rw [Holds.unique b v s h.rhs k.rhs]

def solveAlgorithm : Algorithm rhsLayout (vectorLayout 6)
    (GraphOf fun d => ⟨d.n, d.A⁻¹ *ᵥ d.b⟩) (fun d => solveTime d.n) solve.writes true :=
  Algorithm.ofHoare solve (fun d => solve_eq d.inv d.b)

theorem solve_time : ComputableWithin rhsLayout (vectorLayout 6)
    (GraphOf fun d => ⟨d.n, d.A⁻¹ *ᵥ d.b⟩) (fun d => solveTime d.n) true := solveAlgorithm.computable

theorem inverse_cubic (L : Filter Regular) (pos : ∀ᶠ d in L, 1 ≤ d.n) :
    ComputableInO regularLayout (squareLayout 2)
      (GraphOf fun d => ⟨d.n, d.A⁻¹⟩) L (fun d => d.n^3) true := by
  refine ⟨_, inverse_time, Asymptotics.IsBigO.of_bound 164 ?_⟩
  filter_upwards [pos] with d hd
  simp only [Real.norm_natCast]
  exact_mod_cast (cubic_bound d.n hd).1

theorem solve_cubic (L : Filter RHS) (pos : ∀ᶠ d in L, 1 ≤ d.n) :
    ComputableInO rhsLayout (vectorLayout 6)
      (GraphOf fun d => ⟨d.n, d.A⁻¹ *ᵥ d.b⟩) L (fun d => d.n^3) true := by
  refine ⟨_, solve_time, Asymptotics.IsBigO.of_bound 164 ?_⟩
  filter_upwards [pos] with d hd
  simp only [Real.norm_natCast]
  exact_mod_cast (cubic_bound d.n hd).2

end
end RealRAM.Dense

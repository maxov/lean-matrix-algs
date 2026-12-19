import UniformCut.CutEval

/-! Score a returned vertex list directly. Pay for conversion to the membership
vector expected by the graph quadratic form, in addition to the evaluator. -/
namespace UniformCut.RAM
open RealRAM Sides
noncomputable section

variable {n m : ℕ} (G : RealRAM.Graph n m) (S : Side ℝ (List.finRange n))

/-- The graph keeps its usual layout. Header cell 2 is the side length
and natural bank 3 lists its vertices, in any order without duplicates. -/
def listed : Assertion := fun s =>
  G.Stored s ∧ s.nat 0 2 = S.val.length ∧
    ∀ i : Fin S.val.length, s.nat 3 i = (S.val.get i).val

def mark : Extended 0 := zeros (header 0) 1 ;; scatter (header 2) 1 (.load 3 idx) .one

theorem mark_spec :
    Hoare mark (listed G S) (fun t => G.Stored t ∧ Holds 1 (Cut.indicator S.val.toFinset) t)
      ((3 + n*5) + (3 + S.val.length*10)) := by
  apply liftHoare
  rintro s ⟨g, len, entries⟩
  apply (zeros_spec s (header 0) 1 g.vertices).bind
  rintro u ⟨f, zero⟩
  apply (scatter_spec emptyEnv u (header 2) 1 (.load 3 idx) .one S.val.get (fun _ => 1) 0
    (show u.nat 0 2 = _ by rw [f.nat, len]) zero ?_).post
  · rintro t ⟨k, out⟩
    refine ⟨g.keep (f.trans k) (by decide), fun i => ?_⟩
    have h := Game.point S.val (fun _ => (1:ℝ)) i S.property.1
    rw [CutCertificate.total_get] at h
    rw [out i]
    simpa [Cut.indicator] using h
  · intro i t k
    change t.nat 3 i = _ ∧ (1:ℝ) = 1
    rw [k.nat, f.nat, entries]
    exact ⟨rfl, rfl⟩

def scoreList := mark ;; Cut.evaluate

/-- The total budget uses the vertex count to bound the number of writes. -/
theorem scoreList_spec :
    Hoare scoreList (listed G S) (Cut.output (Cut.score G S.val.toFinset))
      (37 + 24*n + 25*m) := by
  apply ((mark_spec G S).seq (Cut.evaluate_spec G S.val.toFinset)).mono
  have h : S.val.length < n := by
    rw [← List.toFinset_card_of_nodup S.property.1]
    exact (valid S).2
  unfold Cut.time
  omega

end
end UniformCut.RAM

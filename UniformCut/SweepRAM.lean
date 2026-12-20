import GraphAlgorithms.Banked.SweepSort
import UniformCut.Electrical

/-! A strict threshold of either squared part is a competitor in the RAM scan.
The scan uses one sorted permutation of the original scores and its inverse.
Only the price guarantee transfers, since the two scans may break ties differently. -/

namespace UniformCut.RAM
open RealRAM Sides

variable {n m : ℕ} {G : RealRAM.Graph n m} {x : Vec n} {π : RealRAM.Sweep.Order n}
    {b : Bool} {a r A : ℝ}

/-- Squaring preserves strict separation on the upper half and reverses it
on the lower half. The common shift does not affect the order. -/
private theorem part_lt {u v : ℝ}
    (h : Sweep.part b (u - a) < Sweep.part b (v - a)) :
    if b then u < v else v < u := by
  cases b <;> simp only [Sweep.part, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
    split_ifs at h <;> nlinarith

private theorem candidate {c : Vec m} (g : Graph (List.finRange n) (List.finRange m) G.src G.dst)
    (good : Sweep.Good (List.finRange n) (List.finRange m) G.src G.dst c A
      (Sweep.side b (fun i => x i - a) r)) :
    ∃ U : Side ℝ (List.finRange n), RealRAM.Sweep.Candidate x U.val.toFinset ∧
      cost (List.finRange m) c G.src G.dst U.val ≤ A * bal ℝ (List.finRange n) U.val := by
  obtain ⟨U, sel, price⟩ := good_side g _ _ _ good
  refine ⟨U, ⟨valid U, ?_, ?_⟩, price⟩
  · have half := good.2.1
    rw [← selected_indicator g, ← sel, indicator_eq, CutCertificate.total_finRange,
      Cut.sum_indicator, CutCertificate.total_finRange] at half
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at half
    exact_mod_cast half
  · have mem (i : Fin n) : i ∈ U.val.toFinset ↔ r < Sweep.part b (x i - a) := by
      simp [sel, selected]
    have sep (i j : Fin n) (hi : i ∈ U.val.toFinset) (hj : j ∉ U.val.toFinset) :=
      part_lt (lt_of_le_of_lt (not_lt.mp (mt (mem j).mpr hj)) ((mem i).mp hi))
    cases b
    · exact Or.inl fun i hi j hj => sep i j hi hj
    · exact Or.inr fun i hi j hj =>
        sep j i (by simpa using hj) (Finset.mem_compl.mp hi)

/-- A strict threshold witness rules out constant scores. -/
private theorem nonconstant {S : Finset (Fin n)} (hs : RealRAM.Sweep.Candidate x S) :
    ∃ i j, x i < x j := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hs.1.1
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < Sᶜ.card by
    rw [Finset.card_compl, Fintype.card_fin]
    exact Nat.sub_pos_of_lt hs.1.2)
  rcases hs.2.2 with lower | upper
  · exact ⟨i, j, lower i hi j (Finset.mem_compl.mp hj)⟩
  · exact ⟨j, i, upper j hj i (by simpa using hi)⟩

/-- Bank 4 receives the membership vector of an improving side. -/
def Improved (G : RealRAM.Graph n m) (H : ℝ) : Assertion := fun t =>
  G.Stored t ∧ ∃ S, Cut.Valid S ∧ Holds 4 (Cut.indicator S) t ∧ 2 * Cut.expansion G S ≤ H

private theorem improves {c : Vec m} {H : ℝ} (hH : 0 < H) (hA : 0 < A)
    (scale : ∀ e, H * c e = 2 * A * G.weight e)
    (U : Side ℝ (List.finRange n)) (hs : RealRAM.Sweep.Candidate x U.val.toFinset)
    (price : cost (List.finRange m) c G.src G.dst U.val ≤ A * bal ℝ (List.finRange n) U.val) :
    ∀ t, RealRAM.Sweep.Result G x t → Improved G H t := by
  rintro t ⟨g, S, best, _, out⟩
  have bound := rescale U hH hA scale price
  rw [value_eq] at bound
  exact ⟨g, S, best.1.1, out, (mul_le_mul_of_nonneg_left (best.2 _ hs) (by norm_num)).trans bound⟩

/-- With ranks already stored, a linear scan using the original capacities
suffices. The shift and threshold are used only in the proof. -/
theorem scan_halves (g : Graph (List.finRange n) (List.finRange m) G.src G.dst)
    (sorted : Monotone (x ∘ π)) {c : Vec m} {H : ℝ} (hH : 0 < H) (hA : 0 < A)
    (scale : ∀ e, H * c e = 2 * A * G.weight e)
    (good : Sweep.Good (List.finRange n) (List.finRange m) G.src G.dst c A
      (Sweep.side b (fun i => x i - a) r)) :
    Hoare RealRAM.Sweep.scan (RealRAM.Sweep.Table G x π)
      (Improved G H) (RealRAM.Sweep.scanTime n m) := by
  obtain ⟨U, hs, price⟩ := candidate (G := G) g good
  exact (RealRAM.Sweep.scan_signed_spec G x π sorted (nonconstant hs)).weaken
    (fun _ h => ⟨h.graph, h.scores, h.vertex, h.rank⟩) (improves hH hA scale U hs price) le_rfl

/-- A low-energy iterate of a valid walk suffices for a paid sort and sweep.
Energy uses the walk rates. The RAM reads only the original graph and the
iterate, and scores the improvement on the original capacities. -/
theorem sweep_halves (g : Graph (List.finRange n) (List.finRange m) G.src G.dst)
    {ell H : ℝ} {L : ℝ → ℝ} {lam load : Vec m} {w : Walk (Fin n) (Fin m) ℝ}
    (par : Parameters (List.finRange n) A ell L)
    (v : Valid (List.finRange n) (List.finRange m) G.src G.dst ell lam load w)
    (hH : 0 < H) (scale : ∀ e, H * w.c e = 2 * A * G.weight e)
    (center : ∑ i, x i = 0) (pos : 0 < dotProduct x x)
    (energy : v.rateGraph.energy x ≤ dotProduct x x) :
    Hoare RealRAM.Sweep.program (fun s => G.Stored s ∧ Holds 1 x s)
      (Improved G H) (RealRAM.Sweep.time n m) := by
  obtain ⟨a,b,r,_,good⟩ := Slow.cheap _ _ _ _ w.c w.w lam w.h x w.alpha w.beta A ell
    g.allV (fun e => (v.capPos e).le) v.incidence v.ratePos v.occupation v.rate v.dominates
    par.apos par.ellpos.le par.factor (by rwa [CutCertificate.total_finRange])
    (by rw [CutCertificate.total_finRange]; exact pos) (by
      rw [CutCertificate.total_finRange, CutCertificate.total_finRange]
      rw [RealRAM.Graph.energy_eq] at energy
      simpa only [sq, Valid.rateGraph] using! energy)
  obtain ⟨U, hs, price⟩ := candidate (G := G) g good
  exact (RealRAM.Sweep.program_spec G x (nonconstant hs)).post
    (improves hH par.apos scale U hs price)

end UniformCut.RAM

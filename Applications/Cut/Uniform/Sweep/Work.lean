import Algorithms.Graph.Sweep.Work
import Applications.Cut.Uniform.Network.Theory.Electrical

/-! A strict threshold of either squared part is a competitor in the RAM scan.
The scan uses one sorted permutation of the original scores and its inverse.
Only the price guarantee transfers, since the two scans may break ties differently. -/

namespace UniformCut.RAM
open GraphAlgorithms Sides
open MatrixAlgorithms (Vec D vectorEnc)
open Cslib.GenericRAM RAMLib.Algebraic

variable {n m : ℕ} {G : GraphAlgorithms.Graph n m} {x : Vec n} {π : GraphAlgorithms.Sweep.Order n}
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
    ∃ U : Side ℝ (List.finRange n), GraphAlgorithms.Sweep.Candidate x U.val.toFinset ∧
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
private theorem nonconstant {S : Finset (Fin n)} (hs : GraphAlgorithms.Sweep.Candidate x S) :
    ∃ i j, x i < x j := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hs.1.1
  obtain ⟨j, hj⟩ := Finset.card_pos.mp (show 0 < Sᶜ.card by
    rw [Finset.card_compl, Fintype.card_fin]
    exact Nat.sub_pos_of_lt hs.1.2)
  rcases hs.2.2 with lower | upper
  · exact ⟨i, j, lower i hi j (Finset.mem_compl.mp hj)⟩
  · exact ⟨j, i, upper j hj i (by simpa using hi)⟩

/-- Both searches return the indicator in a length-prefixed slice. -/
def Improved (G : GraphAlgorithms.Graph n m) (H : ℝ) (width : ℕ) (t : D) :=
  ∃ S, Cut.Valid S ∧ slice 19 vectorEnc width (List.ofFn (Cut.indicator S)) t ∧
    2 * Cut.expansion G S ≤ H

private theorem improves {c : Vec m} {H : ℝ} (hH : 0 < H) (hA : 0 < A)
    (scale : ∀ e, H * c e = 2 * A * G.weight e)
    (U : Side ℝ (List.finRange n)) (hs : GraphAlgorithms.Sweep.Candidate x U.val.toFinset)
    (price : cost (List.finRange m) c G.src G.dst U.val ≤ A * bal ℝ (List.finRange n) U.val) :
    ∀ {width}, GraphAlgorithms.Sweep.Space width n m → ∀ t,
      GraphAlgorithms.Sweep.Result G x t → Improved G H width t := by
  intro width space t result
  obtain ⟨S,⟨best,_⟩,out⟩ := result.answer space
  have bound := rescale U hH hA scale price
  rw [value_eq] at bound
  exact ⟨S, best.1.1, out, (mul_le_mul_of_nonneg_left (best.2 _ hs) (by norm_num)).trans bound⟩

/-- With ranks already stored, a linear scan using the original capacities
suffices. The shift and threshold are used only in the proof. -/
theorem scan_halves (g : Graph (List.finRange n) (List.finRange m) G.src G.dst)
    (sorted : Monotone (x ∘ π)) {c : Vec m} {H : ℝ} (hH : 0 < H) (hA : 0 < A)
    (scale : ∀ e, H * c e = 2 * A * G.weight e)
    (good : Sweep.Good (List.finRange n) (List.finRange m) G.src G.dst c A
      (Sweep.side b (fun i => x i - a) r)) :
    ∀ {width s}, GraphAlgorithms.Sweep.Space width n m → GraphAlgorithms.Sweep.Table G x π s →
      ∃ t, ExecWithin width GraphAlgorithms.Sweep.scan s t (GraphAlgorithms.Sweep.scanTime n m) ∧
        Improved G H width t := by
  obtain ⟨U, hs, price⟩ := candidate (G := G) g good
  intro width s space table
  obtain ⟨t,run,res,_⟩ := GraphAlgorithms.Sweep.scan_spec sorted (nonconstant hs) space table
  exact ⟨t,run,improves hH hA scale U hs price space t res⟩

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
    ∀ {width} {s : D}, GraphAlgorithms.Sweep.Space width n m →
      OutputsSlice s.mem 0 (GraphAlgorithms.Sweep.request G x).cells →
      ∃ t, ExecWithin width GraphAlgorithms.Sweep.program s t (GraphAlgorithms.Sweep.time n m) ∧
        Improved G H width t := by
  obtain ⟨a,b,r,_,good⟩ := Slow.cheap _ _ _ _ w.c w.w lam w.h x w.alpha w.beta A ell
    g.allV (fun e => (v.capPos e).le) v.incidence v.ratePos v.occupation v.rate v.dominates
    par.apos par.ellpos.le par.factor (by rwa [CutCertificate.total_finRange])
    (by rw [CutCertificate.total_finRange]; exact pos) (by
      rw [CutCertificate.total_finRange, CutCertificate.total_finRange]
      rw [GraphAlgorithms.Graph.energy_eq] at energy
      simpa only [sq, Valid.rateGraph] using! energy)
  obtain ⟨U, hs, price⟩ := candidate (G := G) g good
  intro width s space cells
  obtain ⟨t,run,res,_⟩ := GraphAlgorithms.Sweep.program_spec (G := G) (nonconstant hs) space cells
  exact ⟨t,run,improves hH par.apos scale U hs price space t res⟩

end UniformCut.RAM

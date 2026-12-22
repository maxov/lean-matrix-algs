import Algorithms.Graph.Congestion.Theory.Flow

/-! Definition 5.7 and Fact 5.8 of LRW. An exact minimum cut and maximum
flow give a fair pair for every factor at least one. This is a reference
existence result, independent of the cost of computing an approximate pair. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset

variable {V E : Type} [DecidableEq V] [Fintype E] (G : Network V E)

def Separates (s t : V) (S : Finset V) := s ∈ S ∧ t ∉ S

def pair (s t : V) (q : ℝ) (x : V) : ℝ :=
  (if s = x then q else 0) - (if t = x then q else 0)

theorem pair_sum (s t : V) (q : ℝ) (S : Finset V) :
    (∑ x ∈ S, pair s t q x) = (if s ∈ S then q else 0) - (if t ∈ S then q else 0) := by
  simp [pair,sum_sub_distrib]

structure Fair (s t : V) (a : ℝ) (S : Finset V) (f : E → ℝ) : Prop where
  sep : Separates s t S
  feasible : G.Bounded f 1
  conserves : ∃ q, G.net f = pair s t q
  across : ∀ e, |G.cross S e| * G.cap e ≤ a * (G.cross S e * f e)

variable {G} {s t : V} {a : ℝ} {S : Finset V} {f : E → ℝ}

theorem Fair.approx (h : G.Fair s t a S f) (ha : 0 ≤ a) {T : Finset V}
    (sep : Separates s t T) : G.cut S ≤ a * G.cut T := by
  obtain ⟨q,eq⟩ := h.conserves
  have b := sum_le_sum (s := univ) (fun e _ => h.across e)
  rw [← mul_sum,← net_sum,eq,pair_sum,ite_eq_left h.sep.1,ite_eq_right h.sep.2,sub_zero] at b
  have c := (le_abs_self _).trans (h.feasible.cut_le T)
  rw [eq,pair_sum,ite_eq_left sep.1,ite_eq_right sep.2,sub_zero,one_mul] at c
  exact b.trans (mul_le_mul_of_nonneg_left c ha)

variable [Fintype V] (G)

theorem cut_compl (S : Finset V) : G.cut Sᶜ = G.cut S := by
  apply sum_congr rfl
  intro e _
  by_cases h : G.src e ∈ S <;> by_cases k : G.dst e ∈ S <;> simp [cross,h,k]

theorem exists_fair (ne : s ≠ t) (ha : 1 ≤ a) :
    ∃ S f, G.Fair s t a S f := by
  classical
  let cuts := univ.filter (Separates s t)
  have mem (T : Finset V) : T ∈ cuts ↔ Separates s t T := by simp [cuts]
  have someCut : cuts.Nonempty := ⟨{s},(mem _).mpr ⟨by simp,by simpa using ne.symm⟩⟩
  obtain ⟨U,hU,minU⟩ := exists_min_image cuts G.cut someCut
  obtain ⟨hs,ht⟩ := (mem _).mp hU
  have test (T : Finset V) : |∑ x ∈ T, pair s t (G.cut U) x| ≤ 1 * G.cut T := by
    rw [pair_sum,one_mul]
    by_cases p : s ∈ T <;> by_cases q : t ∈ T
    · simpa [p,q] using G.cut_nonneg T
    · simpa [p,q,abs_of_nonneg (G.cut_nonneg U)] using minU T ((mem _).mpr ⟨p,q⟩)
    · have h := minU Tᶜ ((mem _).mpr ⟨by simpa,by simpa⟩)
      simpa [p,q,cut_compl,abs_of_nonneg (G.cut_nonneg U)] using h
    simpa [p,q] using G.cut_nonneg T
  obtain ⟨j,eq,hj⟩ := (G.routes_iff _ zero_le_one).mpr test
  refine ⟨U,j,⟨hs,ht⟩,hj,⟨_,eq⟩,?_⟩
  let slack := fun e => |G.cross U e| * G.cap e - G.cross U e * j e
  have nn (e : E) (_ : e ∈ univ) : 0 ≤ slack e := by
    apply sub_nonneg.mpr
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using hj e) (abs_nonneg _)
  have z : ∑ e, slack e = 0 := by
    unfold slack
    rw [sum_sub_distrib,← net_sum,eq,pair_sum,ite_eq_left hs,ite_eq_right ht,sub_zero]
    exact sub_self _
  intro e
  have sat := sub_eq_zero.mp ((sum_eq_zero_iff_of_nonneg nn).mp z e (mem_univ e))
  rw [← sat]
  exact le_mul_of_one_le_left (mul_nonneg (abs_nonneg _) (G.nonneg e)) ha

end GraphAlgorithms.Congestion.Network

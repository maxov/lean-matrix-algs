import Applications.Cut.Uniform.Sweep.Theory.FirstOrder

namespace UniformCut.FirstOrder
open GraphAlgorithms
open GraphAlgorithms.Sweep
open MatrixAlgorithms (Vec)
open Finset CutCertificate
noncomputable section
variable {n m : ℕ} {G : GraphAlgorithms.Graph n m} {x : Vec n} {π : Order n}
  {z : Fin n} {A r μ : ℝ} {b : Bool} {p k : ℕ} {S : Finset (Fin n)}

theorem size (π : Order n) (h : k ≤ n) :
    (side π k).card = if n < k+k then n-k else k := by
  unfold side
  split <;> simp only [card_compl,Fintype.card_fin,card_pref π h]

theorem recover (hk : Gap x π k) (hp : Gap x π p)
    (eq : side π k = side π p) : k = p := by
  have ⟨k0,k1⟩ := hk.bounds
  have ⟨p0,p1⟩ := hp.bounds
  have zero := Finset.ext_iff.mp eq (π ⟨0,by omega⟩)
  have card := congrArg Finset.card eq
  rw [size _ k1.le,size _ p1.le] at card
  unfold side at zero
  split_ifs at zero card <;> simp [k0,p0] at zero <;> omega

def events (G : GraphAlgorithms.Graph n m) (x : Vec n) (A μ : ℝ) :=
  SweepScan.candidates (List.finRange n) (List.finRange m) G.src G.dst G.weight A (fun i => x i-μ)

theorem exists_event (sorted : Monotone (x ∘ π)) (hz : z.val = n / 2)
    (h : Eligible G x π A p) :
    ∃ r, (decide (n < p+p),r) ∈ events G x A (x (π z)) ∧
      vertices x (x (π z)) (decide (n < p+p)) r = side π p := by
  obtain ⟨g,cost⟩ := h
  obtain ⟨_,r,hr,eq⟩ := g.threshold sorted z hz
  obtain ⟨b,hb⟩ : ∃ b, vertices x (x (π z)) b r = side π p := by
    rcases eq with eq|eq
    · exact ⟨false,eq.symm⟩
    · exact ⟨true,eq.symm⟩
  have good : Sweep.Good (List.finRange n) (List.finRange m) G.src G.dst G.weight A
      (Sweep.side b (fun i => x i-x (π z)) r) := by
    rw [indicate,good_iff,hb]
    have cand := g.candidate sorted
    refine ⟨cand.1.1,cand.2.1,?_⟩
    unfold side
    split <;> simpa only [Cut.expansion_compl] using cost
  obtain ⟨k,hk,sign,same⟩ := as_break sorted hz hr good
  have e := recover hk.1 g (same.symm.trans hb)
  subst k b
  obtain ⟨a,ha,eq'⟩ := SweepScan.complete (fun i => List.mem_finRange i) hr good
  refine ⟨a,ha,?_⟩
  rw [indicate,indicate] at eq'
  rw [← hb]
  ext i
  have v := congrFun eq' i
  simp only [Cut.indicator] at v
  split_ifs at v <;> simp_all only [iff_self,one_ne_zero,zero_ne_one]

theorem before_unique (l : Earlier n k p) (r : Earlier n p k) : k = p := by
  unfold Earlier at *
  split_ifs at * <;> omega

end
end UniformCut.FirstOrder

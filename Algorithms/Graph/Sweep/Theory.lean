import Algorithms.Graph.Sweep.Theory.Median

namespace GraphAlgorithms.Sweep
open MatrixAlgorithms (Vec)
noncomputable section
open Finset
variable {n m : ℕ} {π : Order n} {G : Graph n m} {x : Vec n}

def lo (G : Graph n m) (π : Order n) (e : Fin m) :=
  min (π.symm (G.src e)) (π.symm (G.dst e))

def hi (G : Graph n m) (π : Order n) (e : Fin m) :=
  max (π.symm (G.src e)) (π.symm (G.dst e))

def diff (G : Graph n m) (π : Order n) : Vec n :=
  Graph.gather (lo G π) G.weight + Graph.gather (hi G π) (-G.weight)

private theorem interval_step (a b k : ℕ) (w : ℝ) :
    (if a < k + 1 ↔ b < k + 1 then 0 else w) =
      (if a < k ↔ b < k then 0 else w) +
      ((if k = min a b then w else 0) + if k = max a b then -w else 0) := by
  split_ifs <;> first | ring1 | omega

theorem capacity_step (G : Graph n m) (π : Order n) (i : Fin n) :
    Cut.capacity G (pref π (i.val + 1)) =
      Cut.capacity G (pref π i.val) + diff G π i := by
  simp only [Cut.capacity, mem_pref, diff, Graph.gather, Pi.add_apply, Pi.neg_apply,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  simp only [← Fin.val_inj]
  exact interval_step (π.symm (G.src e)).val (π.symm (G.dst e)).val i.val (G.weight e)

abbrev price (G : Graph n m) (π : Order n) (k : ℕ) := Cut.expansion G (pref π k)

/-- p stores a prefix length. Zero denotes the absence of a gap so far. -/
structure Leader (G : Graph n m) (x : Vec n) (π : Order n) (k p : ℕ) : Prop where
  valid : p ≠ 0 → Gap x π p
  best : ∀ j, j ≤ k → Gap x π j → p ≠ 0 ∧ price G π p ≤ price G π j

variable {k p : ℕ}

theorem Leader.miss (h : Leader G x π k p) (skip : ¬ Gap x π (k+1)) :
    Leader G x π (k+1) p := by
  refine ⟨h.valid, fun j hj g => h.best j ?_ g⟩
  have : j ≠ k+1 := by rintro rfl; contradiction
  omega

theorem Leader.take (h : Leader G x π k p) (g : Gap x π (k+1))
    (improve : p = 0 ∨ price G π (k+1) < price G π p) :
    Leader G x π (k+1) (k+1) := by
  refine ⟨fun _ => g, fun j hj gj => ⟨by omega, ?_⟩⟩
  rcases lt_or_eq_of_le hj with lt|rfl
  · obtain ⟨ne, le⟩ := h.best j (by omega) gj
    exact (improve.resolve_left ne).le.trans le
  · exact le_rfl

theorem Leader.stay (h : Leader G x π k p)
    (ne : p ≠ 0) (le : price G π p ≤ price G π (k+1)) :
    Leader G x π (k+1) p := by
  refine ⟨h.valid, fun j hj gj => ?_⟩
  rcases lt_or_eq_of_le hj with lt|rfl
  · exact h.best j (by omega) gj
  · exact ⟨ne, le⟩

theorem gap_iff (k : ℕ) (hk : k+1 < n) :
    Gap x π (k+1) ↔ x (π ⟨k,by omega⟩) < x (π ⟨k+1,hk⟩) := by
  constructor
  · rintro ⟨a,b,ha,hb,lt⟩
    rw [← show a = ⟨k,by omega⟩ from Fin.ext (Nat.succ.inj ha),
      ← show b = ⟨k+1,hk⟩ from Fin.ext hb]
    exact lt
  · exact fun lt => ⟨_,_,rfl,rfl,lt⟩

def Optimal (G : Graph n m) (x : Vec n) (S : Finset (Fin n)) :=
  Best G x S ∧ ∃ μ, Median x μ ∧ BestAt G x μ S

theorem Leader.optimal (h : Leader G x π (n-1) p) (sorted : Monotone (x ∘ π))
    (nonconst : ∃ i j, x i < x j) : Optimal G x (side π p) := by
  obtain ⟨k,hk⟩ := exists_gap sorted nonconst
  have bounds := hk.bounds
  have chosen := (h.best k (by omega) hk).1
  have gap := h.valid chosen
  have hb := best_of_min (G := G) sorted gap
    (fun j g => (h.best j (by have := g.bounds; omega) g).2)
  let z : Fin n := ⟨n/2,by omega⟩
  have hm := median_at sorted z rfl
  exact ⟨hb, _, hm, gap.threshold sorted z rfl, fun U hu => hb.2 U (hu.candidate hm)⟩

end
end GraphAlgorithms.Sweep

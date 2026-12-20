import GraphAlgorithms.Banked.SweepOrder

namespace RealRAM.Sweep
noncomputable section
open Finset
variable {n m : ℕ} {π : Order n} {G : Graph n m} {x : Vec n} {s t : Memory}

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

def fill : Extended 0 :=
  .store 3 (.lit 0) .zero ;;
  .forRange (header 0) (.store 3 (.add idx (.lit 1)) (.add (.load 3 idx) (.load 2 idx)))

structure Costs (G : Graph n m) (x : Vec n) (π : Order n) (s : Memory)
    : Prop extends Table G x π s where
  cost : ∀ j, j ≤ n → s.scalar 3 j = Cut.capacity G (pref π j)

theorem fill_spec (G : Graph n m) (x : Vec n) (π : Order n) :
    Hoare fill (fun s => Table G x π s ∧ Holds 2 (diff G π) s) (Costs G x π)
      (3 + (3 + n*11)) := by
  apply liftHoare
  rintro s ⟨h, dx⟩
  let I : ℕ → Assertion := fun k u => ScalarFrame 3 s u ∧
    ∀ j, j ≤ k → u.scalar 3 j = Cut.capacity G (pref π j)
  have init : Hoare (ext := true) (.store 3 (.lit 0) .zero) (· = s) (I 0) 3 := by
    intro t ht
    subst t
    refine ⟨⟨(ScalarFrame.refl 3 s).write 0 0, ?_⟩, le_rfl⟩
    intro j hj
    have : j = 0 := by omega
    subst j
    change (s.write 3 0 0).scalar 3 0 = _
    simp [Cut.capacity]
  apply init.seq
  have step (k : ℕ) (hk : k < n) :
      Hoare (ext := true) (.store 3 (.add idx (.lit 1)) (.add (.load 3 idx) (.load 2 idx)))
        (I k) (I (k+1)) 9 (RealRAM.push k emptyEnv) := by
    intro t ht
    refine ⟨?_, le_rfl⟩
    change I (k+1) (t.write 3 (k+1) (t.scalar 3 k + t.scalar 2 k))
    refine ⟨ht.1.write _ _, ?_⟩
    intro j hj
    rw [read_write]
    by_cases eq : j = k+1
    · rw [ite_eq_left eq, eq, ht.2 k le_rfl]
      have d : t.scalar 2 k = diff G π ⟨k,hk⟩ := ht.1.keep (by decide) dx ⟨k,hk⟩
      rw [d]
      exact (capacity_step G π ⟨k,hk⟩).symm
    · rw [ite_eq_right eq, ht.2 j (by omega)]
  apply (Hoare.loop_const (header 0) n I 9 (P := I 0)
    (fun _ ht => ⟨(h.keep ht.1 (by decide) (by decide)).graph.vertices, ht⟩) step).post
  exact fun _ ht => ⟨h.keep ht.1 (by decide) (by decide), ht.2⟩

end
end RealRAM.Sweep

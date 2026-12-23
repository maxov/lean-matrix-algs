import Algorithms.Laplacian.Elimination.Theory.Incidence.Discrete.Path

/-! Interpret a compact sequential stream as the indexed ticket supply
used by a solver. Each pivot owns a distinct row. Entries beyond the
live degree play no role in the elimination. -/
noncomputable section
namespace GraphAlgorithms.Elim.Incidence.Discrete
variable {n M R q : ℕ} (x : ℕ → Fin R)

def install (k : Fin (n+1)) (a : Store (n+1)) (w : Supply (n+1) M) : Supply (n+1) M where
  pick := w.pick
  u := Function.update w.u k (fun j => ticket (x (offset a + 2*j.val)))
  v := Function.update w.v k (fun j => ticket (x (offset a + 2*j.val + 1)))

def supply (M : ℕ) : {q : ℕ} → (Fin q → Fin (n+1)) → Store (n+1) → Supply (n+1) M
  | 0, _, _ => { blank with pick := fun i => ticket (x i.val) }
  | q+1, v, a =>
    let i := pivot q (x q)
    let k := v i
    install x k a (supply M (v ∘ Pool.remove i) (a.step k (row x a k)))

theorem supply_pick (v : Fin q → Fin (n+1)) (a : Store (n+1)) (i : Fin (n+1)) :
    (supply x M v a).pick i = ticket (x i.val) := by
  induction q generalizing a with
  | zero => rw [supply]
  | succ q ih =>
    rw [supply]
    exact ih _ _

theorem pairs_install (k : Fin (n+1)) {a : Store (n+1)} (le : a.edges.length ≤ M)
    (w : Supply (n+1) M) : pairs (install x k a w) k le = row x a k := by
  let pick (u v : Fin M → Ticket) : Tape (degree a.edges k) :=
    (request a.edges k (fun i => (u (i.castLE (fits k le))).val)
      (fun i => (v (i.castLE (fits k le))).val)
      (fun _ => (u _).property) (fun _ => (v _).property)).input.pairs
  exact congrArg₂ pick (Function.update_self k _ w.u) (Function.update_self k _ w.v)

theorem follow_supply {v : Fin q → Fin (n+1)} (inj : Function.Injective v)
    (hq : q ≤ n+1) {a : Store (n+1)} (le : a.edges.length ≤ M) :
    follow (supply x M v a) v hq a le = (path x v a).1 := by
  induction q generalizing a with
  | zero => rw [follow,path]
  | succ q ih =>
    let i := pivot q (x q)
    let k := v i
    let t := row x a k
    let w := supply x M (v ∘ Pool.remove i) (a.step k t)
    have which : slot (supply x M v a) hq = i := by
      apply Fin.ext
      exact congrArg (fun u : Ticket => Pool.index (q+1) u.val) (supply_pick x v a ⟨q,hq⟩)
    rw [unroll,which,supply,pairs_install,path,tail]
    refine Eq.trans (follow_congr (install x k a w) w _ _ (fun _ _ => rfl) ?_)
      (ih (inj.comp (Pool.remove_inj i)) _ _)
    intro j
    have ne := mt (@inj (Pool.remove i j) i) (Pool.remove_ne i j)
    exact ⟨Function.update_of_ne ne _ _,Function.update_of_ne ne _ _⟩

theorem scans_supply {v : Fin q → Fin (n+1)} (inj : Function.Injective v)
    (hq : q ≤ n+1) {a : Store (n+1)} (le : a.edges.length ≤ M) :
    scans (supply x M v a) v hq a le = (path x v a).2 := by
  induction q generalizing a with
  | zero => rw [scans,path]
  | succ q ih =>
    let i := pivot q (x q)
    let k := v i
    let t := row x a k
    let w := supply x M (v ∘ Pool.remove i) (a.step k t)
    have which : slot (supply x M v a) hq = i := by
      apply Fin.ext
      exact congrArg (fun u : Ticket => Pool.index (q+1) u.val) (supply_pick x v a ⟨q,hq⟩)
    rw [expand_scans,which,supply,pairs_install,path,scanTail,charge]
    apply congrArg (Nat.add _)
    refine Eq.trans (scans_congr (install x k a w) w _ _ (fun _ _ => rfl) ?_)
      (ih (inj.comp (Pool.remove_inj i)) _ _)
    intro j
    have ne := mt (@inj (Pool.remove i j) i) (Pool.remove_ne i j)
    exact ⟨Function.update_of_ne ne _ _,Function.update_of_ne ne _ _⟩

end GraphAlgorithms.Elim.Incidence.Discrete

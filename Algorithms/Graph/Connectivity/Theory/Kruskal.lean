import Algorithms.Foundations.Sequence.DisjointSets
import Algorithms.Graph.Basic.Theory

/-! A descending Kruskal scan records the weight of its last successful
union. A second scan, with that strict lower cutoff, recovers the
components before the entire tied group. -/
noncomputable section
namespace GraphAlgorithms.Kruskal
open RAMLib.Sequence
variable {n m : ℕ} (G : Graph n m) {xs : List (Fin m)}

structure State (n : ℕ) where
  sets : DisjointSets n
  level : ℝ

def start (n : ℕ) : State n := ⟨.singletons n,0⟩

def step (cut : ℝ) (s : State n) (e : Fin m) : State n :=
  if cut < G.weight e then
    ⟨s.sets.union (G.src e) (G.dst e),
      if s.sets.rep (G.src e) = s.sets.rep (G.dst e) then s.level else G.weight e⟩
  else s

def sweep (cut : ℝ) (xs : List (Fin m)) := xs.foldl (step G cut) (start n)

def Respects (d : DisjointSets n) (P : Fin n → Prop) :=
  ∀ i j, d.rep i = d.rep j → (P i ↔ P j)

theorem respects_union {d : DisjointSets n} {P : Fin n → Prop} {i j : Fin n}
    (h : Respects d P) (pair : P i ↔ P j) : Respects (d.union i j) P := by
  intro x y eq
  rcases (d.union_eq i j x y).mp eq with same | ⟨a,b⟩ | ⟨a,b⟩
  · exact h x y same
  · exact (h x i a).trans (pair.trans (h y j b).symm)
  exact (h x j a).trans (pair.symm.trans (h y i b).symm)

theorem respects (cut : ℝ) (P : Fin n → Prop)
    (stable : ∀ e, cut < G.weight e → (P (G.src e) ↔ P (G.dst e))) (xs : List (Fin m)) :
    Respects (sweep G cut xs).sets P := by
  have aux (s : State n) (h : Respects s.sets P) :
      Respects (xs.foldl (step G cut) s).sets P := by
    induction xs generalizing s with
    | nil => exact h
    | cons e es ih =>
      apply ih
      unfold step
      split
      next he => exact respects_union h (stable e he)
      exact h
  exact aux (start n) (fun i j eq => iff_of_eq (congrArg P eq))

theorem closed (cut : ℝ) (all : ∀ e, e ∈ xs) (e : Fin m) (above : cut < G.weight e) :
    let d := (sweep G cut xs).sets
    d.rep (G.src e) = d.rep (G.dst e) := by
  suffices ∀ s : State n, (e ∈ xs ∨ s.sets.rep (G.src e) = s.sets.rep (G.dst e)) →
      (xs.foldl (step G cut) s).sets.rep (G.src e) =
        (xs.foldl (step G cut) s).sets.rep (G.dst e) from this _ (.inl (all e))
  clear all
  induction xs with
  | nil => simp
  | cons a as ih =>
    intro s h
    apply ih
    rcases h with h|h
    · rcases List.mem_cons.mp h with rfl|mem
      · right
        simp [step,above,DisjointSets.union_eq]
      exact .inl mem
    right
    unfold step
    split
    · exact (s.sets.union_eq ..).mpr (.inl h)
    exact h

def Descending (xs : List (Fin m)) := xs.Pairwise fun a b => G.weight b ≤ G.weight a

/-- The result only needs a separating predicate at the strict cutoff
and connectivity at the weak cutoff. This makes the proof independent
of the ordering of vertices, edges, and equal weights. -/
theorem threshold {t : ℝ} (P : Fin n → Prop) (sort : Descending G xs)
    (all : ∀ e, e ∈ xs) (pos : ∀ e, 0 < G.weight e)
    (nontrivial : ∃ i j, P i ∧ ¬P j)
    (upper : ∀ e, t < G.weight e → (P (G.src e) ↔ P (G.dst e)))
    (connected : ∀ Q : Fin n → Prop, (∀ e, t ≤ G.weight e → (Q (G.src e) ↔ Q (G.dst e))) →
      ∀ i j, Q i ↔ Q j) : (sweep G 0 xs).level = t := by
  let done (s : State n) (ys : List (Fin m)) :=
    ∀ e, e ∉ ys → s.sets.rep (G.src e) = s.sets.rep (G.dst e)
  let ok (s : State n) (ys : List (Fin m)) :=
    Respects s.sets P ∨ (s.level = t ∧ ∀ e ∈ ys, G.weight e ≤ t)
  have full (s : State n) (ys : List (Fin m)) (h : done s ys)
      (low : ∀ e ∈ ys, G.weight e < t) (i j : Fin n) : s.sets.rep i = s.sets.rep j := by
    have same := connected (fun k => s.sets.rep i = s.sets.rep k)
      (fun e le => by rw [h e (fun mem => (low e mem).not_ge le)]) i j
    exact same.mp rfl
  suffices ∀ s : State n, done s xs → ok s xs → (xs.foldl (step G 0) s).level = t from
    this (start n) (fun e no => (no (all e)).elim) (.inl (fun i j eq => iff_of_eq (congrArg P eq)))
  clear all
  induction xs with
  | nil =>
    rintro s h (g|g)
    · obtain ⟨i,j,yes,no⟩ := nontrivial
      exact (no ((g i j (full s [] h (by simp) i j)).mp yes)).elim
    exact g.1
  | cons e es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sort
    intro s h g
    apply ih tail
    · intro f outside
      simp only [step,pos,ite_true,DisjointSets.union_eq]
      by_cases eq : f = e
      · subst f; simp
      exact .inl (h f (by simp [eq,outside]))
    unfold ok
    simp only [step,pos,ite_true]
    by_cases eq : s.sets.rep (G.src e) = s.sets.rep (G.dst e)
    · rw [ite_eq_left eq,DisjointSets.union,dite_eq_left eq]
      exact g.imp_right (fun k => ⟨k.1,fun f hf => k.2 f (.tail _ hf)⟩)
    rw [ite_eq_right eq]
    have le : t ≤ G.weight e := by
      by_contra! lt
      apply eq
      apply full s (e::es) h
      intro f hf
      rcases List.mem_cons.mp hf with rfl|mem
      · exact lt
      exact (head _ mem).trans_lt lt
    rcases le.eq_or_lt with same|gt
    · exact .inr ⟨same.symm,fun f hf => (head _ hf).trans_eq same.symm⟩
    rcases g with g|g
    · exact .inl (respects_union g (upper e gt))
    exact (gt.not_ge (g.2 e (.head _))).elim

end GraphAlgorithms.Kruskal

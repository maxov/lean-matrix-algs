import Algorithms.Foundations.Sequence.Numbering
import Algorithms.Graph.Congestion.Theory.Fair

/-! A spanning forest by a stack of oriented edge records. Restart
only when the stack is empty, so a fresh root always begins a new
component. The search uses at most n+2m pops including failed visits. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset RAMLib.Sequence
variable {V E : Type} (G : Network V E)

def parent (a : E × Bool) := if a.2 then G.src a.1 else G.dst a.1
def child (a : E × Bool) := if a.2 then G.dst a.1 else G.src a.1

def Closed (A : Finset V) :=
  ∀ a, G.parent a ∈ A → G.child a ∈ A

variable [DecidableEq V]

inductive Growth (G : Network V E) [Fintype V] : Finset V → List (E × Bool) → Prop
  | done : Growth G univ []
  | restart {A L} (v : V) (fresh : v ∉ A) (closed : G.Closed A)
      (rest : Growth G (insert v A) L) : Growth G A L
  | link {A L} (a : E × Bool) (old : G.parent a ∈ A) (fresh : G.child a ∉ A)
      (rest : Growth G (insert (G.child a) A) L) : Growth G A (a::L)

variable [Fintype V] [Fintype E]

def adjacency := Buckets.group G.parent (pairedOrder E)

theorem adjacency_spec : (∀ v a, a ∈ G.adjacency v ↔ G.parent a = v) ∧
    ∑ v, (G.adjacency v).length = 2*Fintype.card E := by
  classical
  refine ⟨Buckets.group_complete (pairedOrder_nodup _) pairedOrder_mem _,?_⟩
  simpa [adjacency,Buckets.length_group_complete (pairedOrder_nodup _) pairedOrder_mem,mul_comm] using sum_fiberwise univ G.parent (fun _ => (1:ℕ))

variable (adj : V → List (E × Bool))

def explore : ℕ → Finset V → List (E × Bool) → List V → List (E × Bool)
  | 0,_,_,_ => []
  | _+1,_,[],[] => []
  | k+1,A,[],v::vs =>
    if v ∈ A then explore k A [] vs else explore k (insert v A) (adj v) vs
  | k+1,A,a::as,vs =>
    let v := G.child a
    if v ∈ A then explore k A as vs
    else a :: explore k (insert v A) (adj v ++ as) vs

private def Covered (A : Finset V) (st : List (E × Bool)) :=
  (∀ a ∈ st, G.parent a ∈ A) ∧ (∀ a, G.parent a ∈ A → G.child a ∉ A → a ∈ st)

omit [Fintype V] [Fintype E] in
private theorem extend {A : Finset V} {st : List (E × Bool)} (v : V)
    (eq : ∀ v a, a ∈ adj v ↔ G.parent a = v) (old : ∀ a ∈ st, G.parent a ∈ A)
    (cover : ∀ a, G.parent a ∈ A → G.child a ∉ insert v A → a ∈ st) :
    G.Covered (insert v A) (adj v ++ st) := by
  constructor
  · intro a h
    rcases List.mem_append.mp h with m|m
    · exact mem_insert.mpr (.inl ((eq v a).mp m))
    exact mem_insert_of_mem (old a m)
  intro a ha no
  rcases mem_insert.mp ha with m|m
  · exact List.mem_append.mpr (.inl ((eq v a).mpr m))
  exact List.mem_append.mpr (.inr (cover a m no))

omit [Fintype E] in
private theorem charge {A : Finset V} {v : V} (fresh : v ∉ A) :
    (∑ u ∈ (insert v A)ᶜ, (adj u).length) + (adj v).length = ∑ u ∈ Aᶜ, (adj u).length := by
  have eq : (insert v A)ᶜ = Aᶜ.erase v := by ext; simp
  rw [eq,sum_erase_add _ _ (mem_compl.mpr fresh)]

omit [Fintype E] in
private theorem explore_growth (eq : ∀ v a, a ∈ adj v ↔ G.parent a = v)
    (k : ℕ) (A : Finset V) (st : List (E × Bool)) (vs : List V)
    (cv : G.Covered A st) (all : ∀ v, v ∈ A ∨ v ∈ vs)
    (enough : st.length + vs.length + (∑ v ∈ Aᶜ, (adj v).length) ≤ k) :
    G.Growth A (G.explore adj k A st vs) := by
  have done (h : vs = []) : A = univ := by
    ext v
    simpa [h] using all v
  induction k generalizing A st vs with
  | zero =>
    have vs0 : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [explore,done vs0]
    exact .done
  | succ k ih =>
    cases st with
    | nil =>
      cases vs with
      | nil => rw [explore,done rfl]; exact .done
      | cons v vs =>
        have closed : G.Closed A := by
          intro a ha
          by_contra bad
          exact List.not_mem_nil (cv.2 a ha bad)
        rw [explore]
        simp only [List.length_nil,List.length_cons] at enough
        split
        next yes =>
          apply ih _ _ _ cv
          · grind
          · simp; omega
          · grind
        next no =>
          apply Growth.restart v no closed
          have cover := G.extend adj v eq (st := []) (by simp)
            (fun a ha out => (out (mem_insert_of_mem (closed a ha))).elim)
          apply ih _ _ _ (by simpa using cover)
          · grind
          · have := charge adj no
            omega
          · grind
    | cons a st =>
      have old := cv.1 a (by simp)
      have tail : ∀ e ∈ st, G.parent e ∈ A :=
        fun e m => cv.1 e (List.mem_cons_of_mem _ m)
      rw [explore]
      dsimp only
      simp only [List.length_cons] at enough
      split
      next yes =>
        apply ih _ _ _ ⟨tail,?_⟩ all (by omega) done
        intro e he out
        exact (List.mem_cons.mp (cv.2 e he out)).resolve_left (by grind)
      next no =>
        apply Growth.link a old no
        apply ih _ _ _ (G.extend adj _ eq tail ?_)
        · grind
        · have := charge adj no
          rw [List.length_append]
          omega
        · grind
        intro e he out
        have m := cv.2 e he fun h => out (mem_insert_of_mem h)
        exact (List.mem_cons.mp m).resolve_left (by grind)

def spanning := G.explore G.adjacency (Fintype.card V + 2*Fintype.card E)
    ∅ [] (stackOrder V)

theorem spanning_spec : G.Growth ∅ G.spanning := by
  apply G.explore_growth _ G.adjacency_spec.1
  · simp [Covered]
  · simp [stackOrder_mem]
  simp [G.adjacency_spec.2,stackOrder_length]

end GraphAlgorithms.Congestion.Network

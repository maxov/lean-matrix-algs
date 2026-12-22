import Algorithms.Laplacian.Elimination.Theory.Star
import Algorithms.Laplacian.Elimination.Theory.PivotPool
import Algorithms.Laplacian.Elimination.Theory.SampledFactor

/-! A finite supply has one pivot ticket per pool size and two rows of
tickets per vertex. Only the live prefix at a chosen vertex is consumed. -/
namespace GraphAlgorithms.Elim.Incidence
open MatrixAlgorithms (Vec)
open Finset
noncomputable section
variable {n M q : ℕ} {L : Bag n}

abbrev Ticket := Set.Ico (0:ℝ) 1

structure Supply (n M : ℕ) where
  pick : Fin n → Ticket
  u : Fin n → Fin M → Ticket
  v : Fin n → Fin M → Ticket

variable (w : Supply n M)

theorem fits (k : Fin n) (le : L.length ≤ M) : degree L k ≤ M :=
  (List.length_filter_le _ _).trans le

def input (k : Fin n) (le : L.length ≤ M) :=
  request L k (fun i => (w.u k (i.castLE (fits k le))).val)
    (fun i => (w.v k (i.castLE (fits k le))).val)
    (fun _ => (w.u _ _).property) (fun _ => (w.v _ _).property)

def pairs (k : Fin n) (le : L.length ≤ M) : Tape (degree L k) :=
  (input w k le).input.pairs

def slot (w : Supply (n+1) M) (h : q+1 ≤ n+1) : Fin (q+1) :=
  Pool.slot (w.pick ⟨q,h⟩).val (w.pick ⟨q,h⟩).property

theorem step_size {N : ℕ} {b : Store N} (le : b.edges.length ≤ M)
    (k : Fin N) (t : Tape (degree b.edges k)) : (b.step k t).edges.length ≤ M := by
  simpa [Store.step,size] using le

/-- The final mathematical store determined by the very same array of tickets. -/
def follow (w : Supply (n+1) M) : {q : ℕ} → (Fin q → Fin (n+1)) → q ≤ n+1 →
    (a : Store (n+1)) → a.edges.length ≤ M → Store (n+1)
  | 0, _, _, a, _ => a
  | _+1, v, hq, a, le =>
    let i := slot w hq
    let k := v i
    let t := pairs w k le
    follow w (v ∘ Pool.remove i) (Nat.le_of_succ_le hq) (a.step k t) (step_size le k t)

variable {m r : ℕ}

def outcomeNonneg (G : Graph n m) (d : Vec n) (nn : ∀ i, 0 ≤ d i) (hr : 0 < r)
    (w : Supply (n+1) ((m+n)*r)) :=
  follow w Fin.succ (Nat.le_succ n) (Elim.setupNonneg G d nn r hr)
    (split_size (Schur.grounded G d nn) r hr)

def outcome (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i) (hr : 0 < r)
    (w : Supply (n+1) ((m+n)*r)) :=
  follow w Fin.succ (Nat.le_succ n) (Elim.setup G d pos r hr)
    (split_size (Schur.grounded G d (fun i => (pos i).le)) r hr)

end
end GraphAlgorithms.Elim.Incidence

import GraphAlgorithms.SamplingWork
import GraphAlgorithms.Banked.EliminationWork
import GraphAlgorithms.Banked.PivotPool

/-! Append-only incidence rows for sampled elimination. H records all
insertions, in order. A deleted vertex is marked once. Scanning its
neighbor's row later skips the stale copy without searching for a twin. -/
namespace GraphAlgorithms.Elim.Incidence
open RealRAM
noncomputable section
open Finset
variable {n : ℕ} (D : Finset (Fin n)) (H : Bag n) (k : Fin n)

/-- Loops are inert. Keeping them in the mathematical list makes its
order and length agree with the existing fixed-size batch model. -/
def keep (e : Edge n) := decide (e.a = e.b ∨ (e.a ∉ D ∧ e.b ∉ D))
def live := H.filter (keep D)
def eligible (e : Edge n) := decide (other k e ∉ D)

theorem gather (fresh : k ∉ D) :
    (star H k).filter (eligible D k) = star (live D H) k := by
  unfold live star
  rw [List.filter_filter,List.filter_filter]
  congr 1
  funext e
  by_cases eq : e.a = e.b
  · simp [touches,eq]
  by_cases a : k = e.a
  · subst k; simp [keep,touches,eligible,other,eq,fresh]
  by_cases b : k = e.b
  · subst k; simp [keep,touches,eligible,other,eq,fresh,Ne.symm eq]
  simp [touches,a,b]

theorem past (h : k ∈ D) : Quiet (live D H) k := by
  intro e he
  have ok := (List.mem_filter.mp he).2
  simp only [keep,decide_eq_true_eq] at ok
  simp only [touches,decide_eq_false_iff_not]
  grind

theorem erase : live (insert k D) H = rest (live D H) k := by
  unfold live rest
  rw [List.filter_filter]
  congr 1
  funext e
  simp only [keep,touches,mem_insert]
  by_cases eq : e.a = e.b
  · simp [eq]
  by_cases a : k = e.a
  · simp [eq,a]
  by_cases b : k = e.b
  · simp [eq,b]
  simp [eq,a,b,Ne.symm a,Ne.symm b]

theorem insert_batch (t : Tape (degree (live D H) k)) :
    live (insert k D) (H ++ batch (live D H) k t) = update (live D H) k t := by
  unfold update
  rw [live,List.filter_append,← live,erase]
  congr 1
  apply List.filter_eq_self.mpr
  intro e he
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp he
  have ok (j : Fin (degree (live D H) k)) : endpoint (live D H) k j ∉ insert k D := by
    obtain ⟨ne,avoid⟩ := endpoint_ok (live D H) k j
    exact fun mem => (mem_insert.mp mem).elim ne (fun hm => avoid _ (past _ _ _ hm) rfl)
  exact decide_eq_true (Or.inr ⟨ok (t i).1,ok (t i).2⟩)

/-- Number of row entries that can still be visited. Ground can be
omitted from V and remains present in the other rows. -/
def potential (V : Finset (Fin n)) := ∑ i ∈ V, degree H i

theorem pay {V : Finset (Fin n)} (hk : k ∈ V) (B : Bag n) :
    degree H k + potential (H ++ B) (V.erase k) ≤ potential H V + 2 * B.length := by
  have add (i) : degree (H ++ B) i = degree H i + degree B i := by
    simp [degree,star]
  unfold potential
  simp_rw [add]
  rw [sum_add_distrib,← add_assoc,add_sum_erase _ _ hk]
  exact Nat.add_le_add_left (handshake _ _) _

theorem addr_unique (x y : Fin n) (i j : ℕ)
    (h : x.val + n*i = y.val + n*j) : x = y ∧ i = j := by
  have eq : i = j := by
    rcases lt_trichotomy i j with lt|rfl|lt
    · have := Nat.mul_le_mul_left n (show i + 1 ≤ j from lt)
      rw [Nat.mul_succ] at this
      omega
    · rfl
    have := Nat.mul_le_mul_left n (show j + 1 ≤ i from lt)
    rw [Nat.mul_succ] at this
    omega
  subst j
  exact ⟨Fin.ext (Nat.add_right_cancel h),rfl⟩

def addr (x : Fin n) (i : ℕ) := x.val + n*i

structure Row (x : Fin n) (l : Bag n) (s : Memory) : Prop where
  len : s.nat 21 x = l.length
  cells : ∀ i (hi : i < l.length),
    s.nat 22 (addr x i) = (other x l[i]).val ∧ s.scalar 22 (addr x i) = l[i].w

structure Rows (H : Bag n) (s : Memory) : Prop where
  dim : s.nat 0 0 = n
  row : ∀ i, Row i (star H i) s

def Marked (s : Memory) := ∀ i : Fin n, s.nat 23 i = if i ∈ D then 1 else 0

variable {H D} {s t : Memory} {W : Region}
theorem Rows.frame (h : Rows H s) (f : Frame W s t)
    (h₀ : ¬ W (.nat 0)) (h₁ : ¬ W (.nat 21)) (h₂ : ¬ W (.nat 22))
    (h₃ : ¬ W (.scalar 22)) : Rows H t := by
  refine ⟨by rw [f.nat _ h₀,h.dim],fun i => ⟨by rw [f.nat _ h₁,(h.row i).len],?_⟩⟩
  intro j hj
  rw [f.nat _ h₂,f.scalar _ h₃]
  exact (h.row i).cells j hj

theorem Marked.frame (h : Marked D s) (f : Frame W s t) (hn : ¬ W (.nat 23)) :
    Marked D t := fun i => by rw [f.nat _ hn,h i]

end
end GraphAlgorithms.Elim.Incidence

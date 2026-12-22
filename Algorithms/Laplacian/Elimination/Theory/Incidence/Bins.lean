import Algorithms.Laplacian.Elimination.Theory.Incidence.Supply

/-! Realize every branch of the finite law by actual ticket arrays.
Representatives can be chosen anywhere in the corresponding half-open
intervals. The lower endpoints provide a concrete choice. -/
namespace GraphAlgorithms.Elim.Incidence
open MatrixAlgorithms (Vec)
noncomputable section
open Quantile
variable {n M q d : ℕ}

structure Bins where
  pivot : ∀ {q : ℕ}, Fin (q+1) → Ticket
  pivot_ok : ∀ {q : ℕ} (i : Fin (q+1)), Pool.index (q+1) (pivot i).val = i.val
  draw : ∀ {d : ℕ} (u : Vec d), (∀ i, 0 < u i) → Fin d → Ticket
  draw_ok : ∀ {d : ℕ} (u : Vec d) (hu : ∀ i, 0 < u i) (i : Fin d), InBin u (draw u hu i).val i

theorem endpoint_mem (u : Vec d) (hu : ∀ i, 0 < u i) (i : Fin d) :
    cum u i.val / cum u d ∈ Set.Ico (0:ℝ) 1 ∧ InBin u (cum u i.val / cum u d) i := by
  have pos : 0 < cum u d := by
    rw [last]; exact GraphAlgorithms.CliqueSample.total_pos _ (Nat.zero_lt_of_lt i.isLt) hu
  have nn : 0 ≤ cum u i.val := by rw [← first u]; exact mono _ hu (Nat.zero_le _)
  have lt : cum u i.val < cum u (i.val+1) := by rw [succ]; exact lt_add_of_pos_right _ (hu _)
  exact ⟨⟨div_nonneg nn pos.le,(div_lt_one pos).mpr (lt.trans_le (mono _ hu i.isLt))⟩,
    by simpa [InBin,div_mul_cancel₀ _ pos.ne'] using lt⟩

def leftEndpoints : Bins where
  pivot := fun {q} i => ⟨(i.val:ℝ)/(q+1:ℕ),by
    refine ⟨by positivity,(div_lt_one (by positivity)).mpr ?_⟩
    exact_mod_cast i.isLt⟩
  pivot_ok := by
    intro q i
    change ⌊(i.val:ℝ)/(q+1:ℕ) * (q+1:ℕ)⌋₊ = _
    rw [div_mul_cancel₀ _ (by positivity),Nat.floor_natCast]
  draw := fun u hu i => ⟨_,(endpoint_mem u hu i).1⟩
  draw_ok := fun u hu i => (endpoint_mem u hu i).2

def blank : Supply n M :=
  let z : Ticket := ⟨0,le_rfl,one_pos⟩
  ⟨fun _ => z,fun _ _ => z,fun _ _ => z⟩

def fill (f : Fin d → Ticket) (j : Fin M) : Ticket :=
  if hj : j.val < d then f ⟨j,hj⟩ else ⟨0,le_rfl,one_pos⟩

theorem fill_at (f : Fin d → Ticket) (i : Fin d) (le : d ≤ M) :
    fill f (i.castLE le) = f i := by simp [fill]

variable (B : Bins) (w : Supply (n+1) M) {a : Store (n+1)} (hq : q+1 ≤ n+1)
  (i : Fin (q+1)) (k : Fin (n+1)) (le : a.edges.length ≤ M) (t : Tape (degree a.edges k))

def prepend (hq : q+1 ≤ n+1) (i : Fin (q+1)) (k : Fin (n+1))
    (t : Tape (degree a.edges k)) : Supply (n+1) M where
  pick := Function.update w.pick ⟨q,hq⟩ (B.pivot i)
  u := Function.update w.u k (fill fun j => B.draw _ (weights_pos a.edges k) (t j).1)
  v := Function.update w.v k (fill fun j => B.draw (fun _ => 1) (fun _ => one_pos) (t j).2)

theorem slot_prepend : slot (prepend (a := a) B w hq i k t) hq = i := by
  ext
  simp [slot,Pool.slot,prepend,B.pivot_ok]

theorem pairs_prepend : pairs (prepend (a := a) B w hq i k t) k le = t := by
  funext j
  let b := (input (prepend (a := a) B w hq i k t) k le).input
  apply Prod.ext
  · apply (b.pick_iff false j _).mpr
    simp only [b,input,request,Input.weight,Input.tape,Bool.false_eq_true,↓reduceIte,
      prepend,Function.update_self,fill_at]
    exact B.draw_ok _ _ _
  apply (b.pick_iff true j _).mpr
  simp only [b,input,request,Input.weight,Input.tape,↓reduceIte,prepend,Function.update_self,fill_at]
  exact B.draw_ok _ _ _

end
end GraphAlgorithms.Elim.Incidence

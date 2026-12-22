module
public import Algorithms.Foundations.Probability.Trajectory

/-! Relate a remaining tape to its fixed positions in the input table.
The same suffix can be passed to several children of a recursive call. -/
@[expose] public section
namespace SC
variable {S Ω : Type} {n d : ℕ} {t : Fin n → Ω}

structure TapeSuffix (t : Fin n → Ω) (u : Fin d → Ω) : Prop where
  le : d ≤ n
  get : ∀ i, u i = t ⟨n-d+i.val,by have := i.isLt; omega⟩

theorem TapeSuffix.refl (t : Fin n → Ω) : TapeSuffix t t :=
  ⟨le_rfl,fun i => congrArg t (Fin.ext (by simp))⟩

theorem TapeSuffix.empty (t : Fin n → Ω) (u : Fin 0 → Ω) : TapeSuffix t u :=
  ⟨Nat.zero_le _,fun i => Fin.elim0 i⟩

theorem TapeSuffix.tail {a : Fin (d+1) → Ω} (h : TapeSuffix t a) :
    TapeSuffix t (Fin.tail a) := by
  have := h.le
  refine ⟨by omega,fun i => (h.get i.succ).trans (congrArg t (Fin.ext ?_))⟩
  simp only [Fin.val_succ]
  omega

theorem TapeSuffix.head {a : Fin (d+1) → Ω} (h : TapeSuffix t a) :
    a 0 = t ⟨n-(d+1),by have := h.le; omega⟩ := h.get 0

/-- Check a run using an invariant at the current input index. -/
theorem During.indexed {step : S → Ω → S} {before check : S → Ω → Prop}
    {I : ℕ → S → Prop} {s : S} (ok : During step before n s t) (init : I 0 s)
    (next : ∀ i : Fin n, ∀ a, I i.val a → before a (t i) →
      check a (t i) ∧ I (i.val+1) (step a (t i))) :
    During step check n s t := by
  suffices ∀ d (u : Fin d → Ω), TapeSuffix t u → ∀ a, I (n-d) a →
      During step before d a u → During step check d a u by
    exact this n t (.refl _) s (by simpa using init) ok
  intro d
  induction d with
  | zero => intros; trivial
  | succ d ih =>
    intro a h x inv valid
    have le := h.le
    have now := next ⟨n-(d+1),by omega⟩ x inv
    rw [← h.head] at now
    obtain ⟨cur,after⟩ := now valid.1
    exact ⟨cur,ih _ h.tail _ (by rw [show n-d = n-(d+1)+1 by omega]; exact after) valid.2⟩

end SC

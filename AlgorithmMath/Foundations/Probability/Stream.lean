module

public import AlgorithmMath.Foundations.Probability.Finite
import Mathlib.Tactic.FinCases

/-! The finite source is padded only to give accessors a total type.
Splitting the law requires an explicit capacity proof and a proof that
the continuation does not consult a spent position. -/
@[expose] public section
namespace RAMLib.Random
noncomputable section

variable {α : Type} [Fintype α] [Inhabited α] {l m d : ℕ}

def stream (x : Fin l → α) (i : ℕ) := if h : i < l then x ⟨i,h⟩ else default

omit [Fintype α] in
theorem stream_at (x : Fin l → α) {i : ℕ} (h : i < l) : stream x i = x ⟨i,h⟩ :=
  dite_eq_left h

def expectation (l : ℕ) (f : (ℕ → α) → ℝ) := mean fun x : Fin l → α => f (stream x)

theorem truncate (le : m ≤ l) (f : (ℕ → α) → ℝ) (g : (Fin m → α) → ℝ)
    (h : ∀ x : Fin l → α, g (x ∘ Fin.castLE le) ≤ f (stream x)) :
    mean g ≤ expectation l f := by
  rw [← project (Fin.castLE_injective le)]
  exact mean_mono h

theorem draw_one {j : ℕ} (hj : j < l) (f : α → (ℕ → α) → ℝ)
    (away : ∀ z x y, (∀ i, i ≠ j → x i = y i) → f z x = f z y) :
    expectation l (fun x => f (x j) x) = mean (fun z => expectation l (f z)) := by
  unfold expectation
  rw [refresh ⟨j,hj⟩,mean_comm]
  congr 1
  funext z
  congr 1
  funext x
  dsimp only
  rw [stream_at _ hj,Function.update_self]
  apply away
  intro i ne
  unfold stream
  split
  · exact Function.update_of_ne (fun e => ne (congrArg Fin.val e)) _ _
  rfl

def block (p : ℕ) (x : ℕ → α) (j : Fin d) := (x (p + 2*j.val),x (p + 2*j.val + 1))

def pairEquiv (α : Type) (d : ℕ) : (Fin d × Fin 2 → α) ≃ (Fin d → α × α) where
  toFun x i := (x (i,0),x (i,1))
  invFun y ij := if ij.2 = 0 then (y ij.1).1 else (y ij.1).2
  left_inv x := by funext ⟨i,j⟩; fin_cases j <;> rfl
  right_inv y := by funext i; rfl

theorem draw_pairs {p : ℕ} (hp : p+2*d ≤ l)
    (f : (Fin d → α × α) → (ℕ → α) → ℝ)
    (away : ∀ z x y, (∀ i, i < p ∨ p+2*d ≤ i → x i = y i) → f z x = f z y) :
    expectation l (fun x => f (block p x) x) =
      mean (fun z => expectation l (f z)) := by
  let idx (j : Fin d × Fin 2) : Fin l := ⟨p + 2*j.1.val + j.2.val,by omega⟩
  have hi : Function.Injective idx := by
    intro i j h
    have e := congrArg Fin.val h
    simp only [idx] at e
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  let g (z : Fin d × Fin 2 → α) (x : Fin l → α) := f (pairEquiv α d z) (stream x)
  have h := fresh hi g (by
    intro z x y same
    apply away
    intro i outside
    unfold stream
    split
    · apply same
      rintro ⟨j,hj⟩
      have e := congrArg Fin.val hj
      simp only [idx] at e
      omega
    rfl)
  refine Eq.trans ?_ (h.trans (mean_equiv (pairEquiv α d) (fun _ => rfl)))
  apply congrArg mean
  funext x
  have e : block (d := d) p (stream x) = pairEquiv α d (x ∘ idx) := by
    funext j
    unfold block
    rw [stream_at _ (by omega),stream_at _ (by omega)]
    rfl
  dsimp only
  rw [e]

theorem expectation_mono {f g : (ℕ → α) → ℝ} (h : ∀ x, f x ≤ g x) :
    expectation l f ≤ expectation l g := mean_mono fun _ => h _

@[simp] theorem expectation_const (l : ℕ) (c : ℝ) :
    expectation l (fun _ : ℕ → α => c) = c := mean_const _

end
end RAMLib.Random

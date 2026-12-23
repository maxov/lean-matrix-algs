module
public import Mathlib.Data.Nat.Log

/-! Compositional bounds for address arithmetic. The size parameter
is an arbitrary natural-valued function of the input. A polynomial
address fits in a logarithmic number of bits. -/
@[expose] public section
namespace RAMLib.Growth
variable {α : Type} {s f g : α → ℕ}

def Logarithmic (s f : α → ℕ) := ∃ k : ℕ, ∀ x, f x ≤ k*(Nat.log2 (s x)+1)
def Polynomial (s f : α → ℕ) := ∃ k : ℕ, ∀ x, f x ≤ 2^(k*(Nat.log2 (s x)+1))

theorem Polynomial.mono (h : Polynomial s f) (le : ∀ x, g x ≤ f x) : Polynomial s g := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,fun x => (le x).trans (h x)⟩

theorem Logarithmic.mono (h : Logarithmic s f) (le : ∀ x, g x ≤ f x) : Logarithmic s g := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,fun x => (le x).trans (h x)⟩

theorem Logarithmic.bits : Logarithmic s (fun x => Nat.log2 (s x)+1) :=
  ⟨1,by simp⟩

theorem Logarithmic.const (c : ℕ) : Logarithmic s (fun _ => c) :=
  ⟨c,fun _ => Nat.le_mul_of_pos_right _ (by omega)⟩

theorem Logarithmic.add (a : Logarithmic s f) (b : Logarithmic s g) :
    Logarithmic s (fun x => f x+g x) := by
  obtain ⟨i,a⟩ := a
  obtain ⟨j,b⟩ := b
  exact ⟨i+j,fun x => by rw [Nat.add_mul]; exact Nat.add_le_add (a x) (b x)⟩

theorem Logarithmic.max (a : Logarithmic s f) (b : Logarithmic s g) :
    Logarithmic s (fun x => max (f x) (g x)) :=
  (a.add b).mono (fun _ => by omega)

theorem Logarithmic.mul (k : ℕ) (a : Logarithmic s f) :
    Logarithmic s (fun x => k*f x) := by
  obtain ⟨i,a⟩ := a
  exact ⟨k*i,fun x => by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (a x)⟩

theorem Logarithmic.pow_two (a : Logarithmic s f) :
    Polynomial s (fun x => 2^f x) := by
  obtain ⟨i,a⟩ := a
  exact ⟨i,fun x => Nat.pow_le_pow_right (by decide) (a x)⟩

theorem Logarithmic.poly (a : Logarithmic s f) : Polynomial s f :=
  a.pow_two.mono (fun _ => (Nat.lt_two_pow_self (n := _)).le)

theorem Polynomial.log (a : Polynomial s f) : Logarithmic s (fun x => Nat.log2 (f x)) := by
  obtain ⟨i,a⟩ := a
  refine ⟨i,fun x => ?_⟩
  by_cases zero : f x = 0
  · simp [zero]
  exact Nat.le_of_lt_succ ((Nat.log2_lt zero).mpr (by
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos (i*((s x).log2+1))
    have := a x
    omega))

theorem Polynomial.input : Polynomial s s :=
  ⟨1,fun x => by rw [Nat.one_mul]; exact Nat.lt_log2_self.le⟩

theorem Polynomial.const (k : ℕ) : Polynomial s (fun _ => k) :=
  (Logarithmic.const k).poly

theorem Polynomial.add (a : Polynomial s f) (b : Polynomial s g) :
    Polynomial s (fun x => f x+g x) := by
  obtain ⟨i,a⟩ := a
  obtain ⟨j,b⟩ := b
  refine ⟨max i j+1,fun x => ?_⟩
  let t := (s x).log2+1
  have p := (a x).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right t (le_max_left i j)))
  have q := (b x).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right t (le_max_right i j)))
  apply (Nat.add_le_add p q).trans
  rw [← Nat.mul_two,← Nat.pow_succ,Nat.succ_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add le_rfl (show 1 ≤ t by unfold t; omega))

theorem Polynomial.max (a : Polynomial s f) (b : Polynomial s g) :
    Polynomial s (fun x => max (f x) (g x)) :=
  (a.add b).mono (fun _ => by omega)

theorem Polynomial.mul (a : Polynomial s f) (b : Polynomial s g) :
    Polynomial s (fun x => f x*g x) := by
  obtain ⟨i,a⟩ := a
  obtain ⟨j,b⟩ := b
  refine ⟨i+j,fun x => ?_⟩
  rw [Nat.add_mul,Nat.pow_add]
  exact Nat.mul_le_mul (a x) (b x)

theorem Polynomial.pow (k : ℕ) (a : Polynomial s f) :
    Polynomial s (fun x => f x^k) := by
  obtain ⟨i,a⟩ := a
  refine ⟨k*i,fun x => ?_⟩
  rw [Nat.mul_assoc,Nat.mul_comm k, Nat.pow_mul]
  exact Nat.pow_le_pow_left (a x) k

end RAMLib.Growth

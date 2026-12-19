import RealRAM.RandomCode
import RealRAM.Operator

namespace RealRAM.Freivalds
open Random Random.Tree Matrix
noncomputable section

def toggle (ω : Tape) (j : ℕ) : Tape := fun i => if i = j then !(ω i) else ω i
def cons (b : Bool) (ω : Tape) : Tape := fun j => Nat.casesOn j b ω

theorem uniform_pair (n j : ℕ) (hj : j < n) (f g : Tape → ℝ)
    (h : ∀ ω, f ω + g (toggle ω j) ≤ 1) : uniform n f + uniform n g ≤ 1 := by
  induction n generalizing j f g with
  | zero => omega
  | succ n ih =>
    rw [uniform,uniform]
    cases j with
    | zero =>
      have z (b : Bool) (ω : Tape) : toggle (cons b ω) 0 = cons (!b) ω := by
        funext i; cases i <;> simp [toggle,cons]
      have aux (n : ℕ) (f g : Tape → ℝ) (le : ∀ ω, f ω + g ω ≤ 1) :
          uniform n f + uniform n g ≤ 1 := by
        induction n generalizing f g with
        | zero => exact le _
        | succ n ih =>
          rw [uniform,uniform]
          have a := ih (fun ω => f (cons false ω)) (fun ω => g (cons false ω)) (fun ω => le _)
          have b := ih (fun ω => f (cons true ω)) (fun ω => g (cons true ω)) (fun ω => le _)
          unfold cons at a b
          linarith
      have pair (b : Bool) := aux n (fun ω => f (cons b ω)) (fun ω => g (cons (!b) ω))
        (fun ω => by dsimp only; rw [← z]; exact h _)
      have a := pair false
      have b := pair true
      simp only [Bool.not_false,Bool.not_true] at a b
      unfold cons at a b
      linarith
    | succ j =>
      have z (b : Bool) (ω : Tape) : toggle (cons b ω) (j+1) = cons b (toggle ω j) := by
        funext i; cases i <;> simp [toggle,cons]
      have pair (b : Bool) := ih j (by omega) (fun ω => f (cons b ω)) (fun ω => g (cons b ω))
        (fun ω => by dsimp only; rw [← z]; exact h _)
      have a := pair false
      have b := pair true
      unfold cons at a b
      linarith

variable {n : ℕ}
def vector (n : ℕ) (ω : Tape) : Vec n := fun i => (ω i).toNat

theorem separates (M N : Dense.Mat n n) (ne : M ≠ N) :
    ∃ j : Fin n, ∀ ω, M *ᵥ vector n ω = N *ᵥ vector n ω →
      M *ᵥ vector n (toggle ω j) ≠ N *ᵥ vector n (toggle ω j) := by
  have ex : ∃ j : Fin n, M *ᵥ Pi.single j 1 ≠ N *ᵥ Pi.single j 1 := by
    by_contra! h
    exact ne (Matrix.ext_of_mulVec_single h)
  obtain ⟨j,hj⟩ := ex
  refine ⟨j,fun ω h g => hj ?_⟩
  have aux (x y : Vec n) (e : x - y = Pi.single j 1)
      (u : M *ᵥ x = N *ᵥ x) (v : M *ᵥ y = N *ᵥ y) :
      M *ᵥ Pi.single j 1 = N *ᵥ Pi.single j 1 := by
    rw [← e,mulVec_sub,mulVec_sub,u,v]
  cases e : ω j
  · apply aux _ _ _ g h
    ext i
    by_cases hi : i = j
    · subst i; simp [vector,toggle,e]
    simp [vector,toggle,hi,show i.val ≠ j.val from mt Fin.ext hi]
  · apply aux _ _ _ h g
    ext i
    by_cases hi : i = j
    · subst i; simp [vector,toggle,e]
    simp [vector,toggle,hi,show i.val ≠ j.val from mt Fin.ext hi]

open Classical in
theorem one_sided (M N : Dense.Mat n n) (ne : M ≠ N) (t : Law) (accept : Memory → Prop)
    (correct : ∀ ω, accept (t.walk ω 0).1.value → M *ᵥ vector n ω = N *ᵥ vector n ω) :
    t.prob (fun a _ => accept a.value) ≤ 1/2 := by
  obtain ⟨j,hj⟩ := separates M N ne
  let f (ω : Tape) : ℝ := if accept (t.walk ω 0).1.value then 1 else 0
  have h := uniform_pair (max n t.depth) j (lt_of_lt_of_le j.isLt (le_max_left ..)) f f (by
    intro ω
    unfold f
    split_ifs
    · exact False.elim (hj ω (correct _ ‹_›) (correct _ ‹_›))
    all_goals norm_num)
  unfold Tree.prob
  rw [← Tree.padded t (max n t.depth) (le_max_right ..)]
  change uniform (max n t.depth) f ≤ _
  linarith

end
end RealRAM.Freivalds

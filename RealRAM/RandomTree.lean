import RealRAM.Complexity
import Mathlib.Tactic.Linarith

namespace RealRAM.Random
noncomputable section

abbrev Tape := ℕ → Bool

/-- A fork is precisely one fair draw. Leaves carry the joint observation. -/
inductive Tree (α : Type) where
  | leaf (x : α)
  | fork (l r : Tree α)

namespace Tree
variable {α β : Type}

def bind (f : α → Tree β) : Tree α → Tree β
  | .leaf x => f x
  | .fork l r => .fork (l.bind f) (r.bind f)

def depth : Tree α → ℕ
  | .leaf _ => 0
  | .fork l r => max l.depth r.depth + 1

def walk (ω : Tape) (i : ℕ) : Tree α → α × ℕ
  | .leaf x => (x,0)
  | .fork l r =>
    let p := if ω i then r.walk ω (i+1) else l.walk ω (i+1)
    (p.1,p.2+1)

theorem cap (t : Tree α) (ω : Tape) (i : ℕ) : (t.walk ω i).2 ≤ t.depth := by
  induction t generalizing i with
  | leaf => exact le_rfl
  | fork l r hl hr =>
    simp only [walk,depth]
    split <;> specialize hl (i+1) <;> specialize hr (i+1) <;> omega

theorem prefix_eq (t : Tree α) (ω ν : Tape) (i : ℕ)
    (h : ∀ j < (t.walk ω i).2, ω (i+j) = ν (i+j)) : t.walk ω i = t.walk ν i := by
  induction t generalizing i with
  | leaf => rfl
  | fork l r hl hr =>
    have e := h 0 (by simp [walk])
    simp only [Nat.add_zero] at e
    simp only [walk,← e] at h ⊢
    clear e
    split at h <;> simp only [ite_true,Bool.false_eq_true,ite_false, *]
    · rw [hr (i+1) (fun j hj => by rw [add_assoc,add_comm 1 j]; exact h (j+1) (by omega))]
    · rw [hl (i+1) (fun j hj => by rw [add_assoc,add_comm 1 j]; exact h (j+1) (by omega))]

theorem walk_bind (t : Tree α) (f : α → Tree β) (ω : Tape) (i : ℕ) :
    (t.bind f).walk ω i =
      let a := t.walk ω i
      let b := (f a.1).walk ω (i+a.2)
      (b.1,a.2+b.2) := by
  induction t generalizing i with
  | leaf => simp [bind,walk]
  | fork l r hl hr =>
    cases h : ω i <;> simp [bind,walk,h,hl,hr,Nat.add_assoc,Nat.add_comm]

/-- The payoff sees the number of bits as well as the leaf. -/
def expect (f : α → ℕ → ℝ) : Tree α → ℝ
  | .leaf x => f x 0
  | .fork l r => (l.expect (fun x d => f x (d+1)) + r.expect (fun x d => f x (d+1))) / 2

theorem const (t : Tree α) (c : ℝ) : t.expect (fun _ _ => c) = c := by
  induction t with
  | leaf => rfl
  | fork l r hl hr => simp only [expect,hl,hr]; ring

theorem total (t : Tree α) : t.expect (fun _ _ => 1) = 1 := t.const 1

theorem expectation_bind (t : Tree α) (f : α → Tree β) (g : β → ℕ → ℝ) :
    (t.bind f).expect g = t.expect (fun x i => (f x).expect (fun y j => g y (i+j))) := by
  induction t generalizing g with
  | leaf => simp [bind,expect]
  | fork l r hl hr => simp only [bind,expect,hl,hr,Nat.succ_add]

theorem mono (t : Tree α) {f g : α → ℕ → ℝ} (h : ∀ x i, f x i ≤ g x i) :
    t.expect f ≤ t.expect g := by
  induction t generalizing f g with
  | leaf => exact h _ _
  | fork l r hl hr =>
    rw [expect,expect]
    exact div_le_div_of_nonneg_right (add_le_add (hl (fun x i => h x (i+1)))
      (hr (fun x i => h x (i+1)))) (by norm_num)

theorem linear (t : Tree α) (f g : α → ℕ → ℝ) (c : ℝ) :
    t.expect (fun x i => f x i + c * g x i) = t.expect f + c * t.expect g := by
  induction t generalizing f g with
  | leaf => rfl
  | fork l r hl hr => simp only [expect,hl,hr]; ring

/-- Uniform enumeration of all length-n Boolean strings in order of use.
The arbitrary tail is fixed *before* evaluating the string. -/
def uniform : ℕ → (Tape → ℝ) → ℝ
  | 0, f => f (fun _ => false)
  | n+1, f =>
    (uniform n (fun ω => f (fun j => Nat.casesOn j false ω)) +
     uniform n (fun ω => f (fun j => Nat.casesOn j true ω))) / 2

theorem uniform_const (n : ℕ) (c : ℝ) : uniform n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [uniform,ih]; ring

theorem shift (t : Tree α) (ω : Tape) (i : ℕ) :
    t.walk ω i = t.walk (fun j => ω (i+j)) 0 := by
  have aux (u : Tree α) (i k : ℕ) : u.walk ω (i+k) = u.walk (fun j => ω (i+j)) k := by
    induction u generalizing k with
    | leaf => rfl
    | fork l r hl hr => simp only [walk,add_assoc,hl,hr]
  exact aux t i 0

theorem padded (t : Tree α) (n : ℕ) (h : t.depth ≤ n) (f : α → ℕ → ℝ) :
    uniform n (fun ω => f (t.walk ω 0).1 (t.walk ω 0).2) = t.expect f := by
  induction t generalizing n f with
  | leaf x => exact uniform_const n (f x 0)
  | fork l r hl hr =>
    cases n with
    | zero => simp [depth] at h
    | succ n =>
      simp only [depth,Nat.succ_le_succ_iff,max_le_iff] at h
      have step (u : Tree α) (b : Bool) (ω : Tape) :
          u.walk (fun j => Nat.casesOn j b ω) 1 = u.walk ω 0 := by
        rw [shift]
        simp [Nat.add_comm 1]
      simp only [uniform,walk,step,expect]
      exact congrArg (· / 2) (congrArg₂ (· + ·) (hl n h.1 (fun x i => f x (i+1))) (hr n h.2 (fun x i => f x (i+1))))

open Classical in
def prob (t : Tree α) (p : α → ℕ → Prop) :=
  t.expect fun x i => if p x i then 1 else 0

/-- Membership includes the depth. This lets a history carry elapsed
time, an adaptive next request or the entire previous transcript. -/
inductive Reaches : Tree α → α → ℕ → Prop where
  | here (x : α) : Reaches (.leaf x) x 0
  | left {l r : Tree α} {x i} : Reaches l x i → Reaches (.fork l r) x (i+1)
  | right {l r : Tree α} {x i} : Reaches r x i → Reaches (.fork l r) x (i+1)

theorem mono_on (t : Tree α) {f g : α → ℕ → ℝ}
    (h : ∀ x i, t.Reaches x i → f x i ≤ g x i) : t.expect f ≤ t.expect g := by
  induction t generalizing f g with
  | leaf x => exact h _ _ (.here x)
  | fork l r hl hr =>
    rw [expect,expect]
    exact div_le_div_of_nonneg_right (add_le_add (hl (fun x i hi => h x (i+1) (.left hi)))
      (hr (fun x i hi => h x (i+1) (.right hi)))) (by norm_num)

theorem Reaches.tape {t : Tree α} {a : α} {i : ℕ} (h : t.Reaches a i) :
    ∃ ω, t.walk ω 0 = (a,i) := by
  induction h with
  | here x => exact ⟨fun _ => false,rfl⟩
  | @left l r x i h ih =>
    obtain ⟨ω,hw⟩ := ih
    let ν : Tape := fun j => Nat.casesOn j false ω
    have e : l.walk ν 1 = (x,i) := by rw [Tree.shift]; simpa [ν,add_comm 1] using hw
    exact ⟨ν,by change ((l.walk ν 1).1,(l.walk ν 1).2+1) = _; rw [e]⟩
  | @right l r x i h ih =>
    obtain ⟨ω,hw⟩ := ih
    let ν : Tape := fun j => Nat.casesOn j true ω
    have e : r.walk ν 1 = (x,i) := by rw [Tree.shift]; simpa [ν,add_comm 1] using hw
    exact ⟨ν,by change ((r.walk ν 1).1,(r.walk ν 1).2+1) = _; rw [e]⟩

end Tree
end
end RealRAM.Random

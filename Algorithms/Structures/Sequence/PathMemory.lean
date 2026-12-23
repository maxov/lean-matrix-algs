module
public import Algorithms.Structures.Sequence.Flush

/-! Six cells per node precede the parent table. A leaf's lazy
tag is unused. This lets shifts update leaves and branches identically. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.PathNode
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence PathLookup
variable {α : Type} {h b w p : ℕ} {a : Layout α} {s t : Machine}


def slot (a : Layout α) (h : ℕ) (k : α) := (a.addr h k - a.start)*3

structure Arena (w b : ℕ) (a : Layout α) : Prop extends Space w b a where
  reserve : 6*(b*a.size) < a.start

def arena (b : ℕ) {n : ℕ} (labels : α ↪ Fin n) : Layout α :=
  ⟨6*(b*n)+1,Nat.succ_pos _,n,labels⟩

theorem arena_fit {n : ℕ} (labels : α ↪ Fin n) (small : n ≤ 2^b) (wide : 2*b+10 ≤ w) :
    Arena w b (arena b labels) := by
  have sq := Nat.mul_le_mul (Nat.lt_two_pow_self (n := b)).le small
  have := Nat.lt_two_pow_self (n := b)
  have nz := Nat.mul_pos (by omega : 0 < 2^b) (by omega : 0 < 2^b)
  exact ⟨space wide small (by simp only [arena]; omega),Nat.lt_succ_self _⟩

theorem slot_eq (a : Layout α) (n : ℕ) (k : α) :
    slot a n k = 6*(n*a.size + (a.label k).val) := by
  unfold slot Layout.addr
  omega

theorem Arena.bound (ar : Arena w b a) (n) (hn : n < b) (k : α) :
    slot a n k + 6 < a.start := by
  have := ar.reserve
  have lim := Nat.mul_le_mul_right a.size hn
  rw [Nat.succ_mul] at lim
  have := (a.label k).isLt
  rw [slot_eq]
  omega

theorem Arena.start (ar : Arena w b a) : a.start < 2^w := by
  have r := ar.room
  unfold Layout.buffer at r
  omega

theorem slots {n m : ℕ} {i j : α} (diff : n ≠ m ∨ i ≠ j) :
    slot a n i+6 ≤ slot a m j ∨ slot a m j+6 ≤ slot a n i := by
  have ne : a.addr n i ≠ a.addr m j := fun eq =>
    diff.elim (fun no => no (a.unique eq).1) (fun no => no (a.unique eq).2)
  unfold Layout.addr at ne
  rw [slot_eq,slot_eq]
  omega

def links (a : Layout α) : {n : ℕ} → Raw α n → List (ℕ ⊕ ℝ)
  | _,.leaf _ => [.inl 0,.inl 0,.inl 0]
  | n+1,.two _ _ _ l r => [.inl (a.addr n l.best.1),.inl (a.addr n r.best.1),.inl 0]
  | n+1,.three _ _ _ l m r =>
    [.inl (a.addr n l.best.1),.inl (a.addr n m.best.1),.inl (a.addr n r.best.1)]

def tag (d : ℝ) : Raw α h → Prop
  | .leaf _ => True
  | .two _ _ v _ _ | .three _ _ v _ _ _ => d = v

def cells (a : Layout α) (r : Raw α h) (d : ℝ) :=
  [.inr r.best.2,.inr d,.inl r.count] ++ links a r

theorem size_cells (a : Layout α) (r : Raw α h) (d : ℝ) :
    (cells a r d).length = 6 := by cases r <;> rfl

def Node (a : Layout α) (s : Machine) (r : Raw α h) :=
  ∃ d, tag d r ∧ Record.Packed s (slot a h r.best.1) (cells a r d)

def descendants (a : Layout α) (s : Machine) : {h : ℕ} → Raw α h → Prop
  | _,.leaf _ => True
  | _,.two _ _ _ x y => (Node a s x ∧ descendants a s x) ∧ (Node a s y ∧ descendants a s y)
  | _,.three _ _ _ x y z => (Node a s x ∧ descendants a s x) ∧
    (Node a s y ∧ descendants a s y) ∧ (Node a s z ∧ descendants a s z)

def Lives (a : Layout α) (s : Machine) (x : Tree α h) :=
  Node a s x.val ∧ descendants a s x.val


variable {r : Raw α h} {x : Tree α h}

def Same (a : Layout α) (s t : Machine) (n : ℕ) (k : α) :=
  ∀ j, slot a n k ≤ j → j < slot a n k + 6 → t.mem j = s.mem j

theorem Node.frame (ok : Node a s r) (same : Same a s t h r.best.1) :
    Node a t r := by
  obtain ⟨d,tag,packed⟩ := ok
  exact ⟨d,tag,packed.frame (by rw [size_cells]; exact same)⟩

theorem descendants_frame (ok : descendants a s x.val)
    (same : ∀ n < h, ∀ k ∈ x.keys, Same a s t n k) : descendants a t x.val := by
  induction h with
  | zero => obtain ⟨r,hr⟩ := x; cases r; trivial
  | succ h ih =>
    have sub (y : Tree α h) (ok : Lives a s y) (inside : ∀ k ∈ y.keys, k ∈ x.keys) :
        Lives a t y :=
      ⟨ok.1.frame (same h (Nat.lt_succ_self _) _ (inside _ y.key_mem)),
       ih ok.2 (fun n hn k hk => same n (by omega) k (inside _ hk))⟩
    obtain ⟨r,hr⟩ := x
    cases r with
    | two _ _ _ l r =>
      have eq : Tree.keys (⟨Raw.two _ _ _ l r,hr⟩ : Tree α (h+1)) =
          Tree.keys (⟨l,hr.1⟩ : Tree α h) ++ Tree.keys (⟨r,hr.2.1⟩ : Tree α h) := by
        simp [Tree.keys,Tree.items,Raw.items,List.map_map,offset,Function.comp_def]
      exact ⟨sub ⟨l,hr.1⟩ ok.1 (by rw [eq]; exact fun _ => List.mem_append_left _),
        sub ⟨r,hr.2.1⟩ ok.2 (by rw [eq]; exact fun _ => List.mem_append_right _)⟩
    | three _ _ _ l m r =>
      have eq : Tree.keys (⟨Raw.three _ _ _ l m r,hr⟩ : Tree α (h+1)) =
          Tree.keys (⟨l,hr.1⟩ : Tree α h) ++ (Tree.keys (⟨m,hr.2.1⟩ : Tree α h) ++
            Tree.keys (⟨r,hr.2.2.1⟩ : Tree α h)) := by
        simp [Tree.keys,Tree.items,Raw.items,List.map_map,offset,Function.comp_def]
      exact ⟨sub ⟨l,hr.1⟩ ok.1 (by rw [eq]; exact fun _ => List.mem_append_left _),
        sub ⟨m,hr.2.1⟩ ok.2.1 (by rw [eq]; exact fun _ h => List.mem_append_right _ (List.mem_append_left _ h)),
        sub ⟨r,hr.2.2.1⟩ ok.2.2 (by rw [eq]; exact fun _ h => List.mem_append_right _ (List.mem_append_right _ h))⟩

theorem Lives.frame (ok : Lives a s x)
    (same : ∀ n ≤ h, ∀ k ∈ x.keys, Same a s t n k) : Lives a t x :=
  ⟨ok.1.frame (same h le_rfl _ x.key_mem),descendants_frame ok.2 (fun n hn => same n hn.le)⟩

end RAMLib.Algebraic.PathNode

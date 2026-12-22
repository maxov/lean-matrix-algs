module
public import Algorithms.Foundations.Sequence.Batch

/-! The indexed version of join agrees with the original sequence
operation. Its parent-table traffic is bounded by four entries per
visited level. The root marker is installed separately. -/
@[expose] public section
noncomputable section
namespace RAMLib.Sequence
variable {α : Type} {h k : ℕ}

namespace Guide
variable [DecidableEq α] {g : Guide α}

omit [DecidableEq α] in
def leftJoin (x : Tree α k) : (d : ℕ) → Tree α (k+d) → Batch α (k+d)
  | 0,t => .pair x t [] []
  | d+1,t => match t.children with
    | .two a b => (leftJoin x d a).left b
    | .three a b c => (leftJoin x d a).left₂ b c

theorem leftJoin_spec {x : Tree α k} (hx : Inner g x) (d : ℕ)
    {t : Tree α (k+d)} (ht : Inner g t) :
    (leftJoin x d t).erase = (prepend x d t).1 ∧
    (leftJoin x d t).Valid g ∧ (leftJoin x d t).size ≤ 4*d := by
  induction d with
  | zero => exact ⟨rfl,⟨hx.keep,ht.keep⟩,Nat.zero_le _⟩
  | succ d ih =>
    rw [children] at ht
    rw [leftJoin,prepend]
    generalize t.children = br at ht ⊢
    cases br with
    | two a b =>
      obtain ⟨ha,hb,_⟩ := ht
      obtain ⟨eq,ok,le⟩ := ih ha
      exact ⟨by simp [eq],ok.left hb,
        (Batch.size_left ..).trans (by omega)⟩
    | three a b c =>
      obtain ⟨ha,hb,hc,_⟩ := ht
      obtain ⟨eq,ok,le⟩ := ih ha
      exact ⟨by simp [eq],ok.left₂ hb hc,
        (Batch.size_left₂ ..).trans (by omega)⟩

omit [DecidableEq α] in
def rightJoin (x : Tree α k) : (d : ℕ) → Tree α (k+d) → Batch α (k+d)
  | 0,t => .pair t x [] []
  | d+1,t => match t.children with
    | .two a b => (rightJoin x d b).right a
    | .three a b c => (rightJoin x d c).right₂ a b

theorem rightJoin_spec {x : Tree α k} (hx : Inner g x) (d : ℕ)
    {t : Tree α (k+d)} (ht : Inner g t) :
    (rightJoin x d t).erase = (append x d t).1 ∧
    (rightJoin x d t).Valid g ∧ (rightJoin x d t).size ≤ 4*d := by
  induction d with
  | zero => exact ⟨rfl,⟨ht.keep,hx.keep⟩,Nat.zero_le _⟩
  | succ d ih =>
    rw [children] at ht
    rw [rightJoin,append]
    generalize t.children = br at ht ⊢
    cases br with
    | two a b =>
      obtain ⟨ha,hb,_⟩ := ht
      obtain ⟨eq,ok,le⟩ := ih hb
      exact ⟨by simp [eq],ok.right ha,
        (Batch.size_right ..).trans (by omega)⟩
    | three a b c =>
      obtain ⟨ha,hb,hc,_⟩ := ht
      obtain ⟨eq,ok,le⟩ := ih hc
      exact ⟨by simp [eq],ok.right₂ ha hb,
        (Batch.size_right₂ ..).trans (by omega)⟩

omit [DecidableEq α] in
def merge (a b : Chunk α) : Chunk α × Log α :=
  if e : a.height ≤ b.height then
    let d := b.height - a.height
    (leftJoin a.tree d (b.tree.resize (by unfold d; omega))).finish
  else
    let d := a.height - b.height
    (rightJoin b.tree d (a.tree.resize (by unfold d; omega))).finish

omit [DecidableEq α] in
theorem Inner.resize {t : Tree α h} (ht : Inner g t) (e : h = k) :
    Inner g (t.resize e) := by subst k; exact ht

theorem merge_spec (a b : Chunk α) (ha : Inner g a.tree) (hb : Inner g b.tree) :
    (merge a b).1 = (join a b).1 ∧ Builds g (merge a b).1.tree (merge a b).2 ∧
    (merge a b).2.length ≤ 4*(join a b).2 := by
  let R := fun (p : Chunk α × Log α) (q : Chunk α × ℕ) =>
    p.1 = q.1 ∧ Builds g p.1.tree p.2 ∧ p.2.length ≤ 4*q.2
  change R (merge a b) (join a b)
  unfold merge join
  split
  next he =>
    dsimp only [R]
    obtain ⟨eq,ok,le⟩ := leftJoin_spec ha (b.height-a.height) (hb.resize (by omega))
    rw [(prepend_spec ..).2]
    exact ⟨(Batch.erase_finish _).trans (congrArg Carry.finish eq),ok.finish,
      (Batch.size_finish _).trans (by omega)⟩
  next he =>
    dsimp only [R]
    obtain ⟨eq,ok,le⟩ := rightJoin_spec hb (a.height-b.height) (ha.resize (by omega))
    rw [(append_spec ..).2]
    exact ⟨(Batch.erase_finish _).trans (congrArg Carry.finish eq),ok.finish,
      (Batch.size_finish _).trans (by omega)⟩

end Guide
end RAMLib.Sequence

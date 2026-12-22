module
public import Algorithms.Foundations.Sequence.Merge

/-! A pending sequence pairs a rope with its edits. Joining two such
sequences needs no intermediate table reads. The logs are applied in
order when the new sequence becomes visible. -/
@[expose] public section
noncomputable section
namespace RAMLib.Sequence
variable {α : Type} {h k : ℕ}

namespace Rope
open Guide

def keys (r : Rope α) := r.items.map Prod.fst

def Ready (g : Guide α) : Rope α → Prop
  | .empty => True
  | .full t => Inner g t.tree

@[simp] theorem keys_empty : (empty : Rope α).keys = [] := rfl
@[simp] theorem keys_pack (t : Tree α h) : (pack t).keys = t.keys := rfl
@[simp] theorem cat_keys (l r : Rope α) :
    (l.cat r).1.keys = l.keys ++ r.keys := by simp [keys]

theorem Ready.frame {g a : Guide α} {r : Rope α} (ok : Ready g r)
    (same : ∀ n, ∀ x ∈ r.keys, a n x = g n x) : Ready a r := by
  cases r with
  | empty => trivial
  | full t => exact Inner.frame ok fun n _ => same n

variable [DecidableEq α] {g : Guide α}

abbrev Installs (g : Guide α) (r : Rope α) (u : Log α) :=
  Plan g r.keys u (fun a => Ready a r)

theorem Ready.keep {r : Rope α} (ok : Ready g r) : Installs g r [] :=
  ⟨by simp [Within],Bounded.nil _,fun h => h.frame,fun _ same => ok.frame same⟩

omit [DecidableEq α] in
def link : Rope α → Rope α → Rope α × Log α
  | .empty,r => (r,[])
  | l,.empty => (l,[])
  | .full a,.full b => let (t,u) := merge a b; (.full t,u)

theorem link_spec {l r : Rope α} (hl : Ready g l) (hr : Ready g r) :
    (link l r).1 = (cat l r).1 ∧ Installs g (link l r).1 (link l r).2 ∧
    (link l r).2.length ≤ 4*(cat l r).2 := by
  cases l with
  | empty => exact ⟨rfl,hr.keep,Nat.zero_le _⟩
  | full a =>
    cases r with
    | empty => exact ⟨rfl,hl.keep,Nat.zero_le _⟩
    | full b =>
      obtain ⟨eq,ok,le⟩ := merge_spec a b hl hr
      exact ⟨congrArg full eq,ok,le⟩

theorem combine {l r : Rope α} {u v : Log α} (p : Installs g l u) (q : Installs g r v)
    (nd : (l.keys++r.keys).Nodup) :
    (link l r).1 = (cat l r).1 ∧
    Installs g (link l r).1 (u ++ v ++ (link l r).2) ∧
    (link l r).2.length ≤ 4*(cat l r).2 := by
  have both := p.both q
  obtain ⟨hl,hr⟩ := both.done nd
  obtain ⟨eq,ok,le⟩ := link_spec hl hr
  refine ⟨eq,?_,le⟩
  have keys_eq : (link l r).1.keys = l.keys ++ r.keys := by rw [eq,cat_keys]
  unfold Installs
  refine Plan.thenRun (P := fun a => Ready a l ∧ Ready a r) ?_ ok.withinKeys ok.bounded
    (fun h => h.frame) ?_
  · rw [keys_eq]; exact both
  · intro a nodup ready
    exact (link_spec ready.1 ready.2).2.1.done nodup

def mark : Rope α → Log α
  | .empty => []
  | .full a => [⟨a.height,a.tree.key,none⟩]

def Indexed (g : Guide α) : Rope α → Prop
  | .empty => True
  | .full t => Root g t.tree

theorem Installs.close {r : Rope α} {u : Log α} (ok : Installs g r u) :
    Plan g r.keys (u ++ r.mark) (fun a => Indexed a r) := by
  refine ok.thenRun ?_ ?_ ?_ ?_
  · cases r with
    | empty => simp [Within,mark]
    | full t =>
      change Within [⟨_,_,_⟩] t.tree.keys
      simp [Within,t.tree.key_mem]
  · cases r with
    | empty => exact Bounded.nil _
    | full t =>
      intro w fit
      have ht := height_lt t.tree (w := w) (by
        rw [keys,List.length_map] at fit; exact fit)
      simp [mark,ht]
  · intro a b valid same
    cases r with
    | empty => trivial
    | full t =>
      exact ⟨Inner.frame valid.1 (fun n _ => same n),
        (same _ _ t.tree.key_mem).trans valid.2⟩
  · intro a _ ready
    cases r with
    | empty => trivial
    | full t =>
      exact ⟨Inner.put ready _ _,by simp [run,mark,put]⟩

end Rope
end RAMLib.Sequence

module
public import Computation.Random.Online.Requests
public import Computation.Random.Online.Simulation.CPU
import all CslibFrontier.Computability.GenericRAM.Structured

/-! A deterministic fragment between two random stages cannot spend
queries. It suffices to preserve the continuation invariant on each
successful operation. Faults and infinite loops require no totality
assumption, even off the event on which the algorithm is correct. -/
@[expose] public section
noncomputable section
namespace RAMLib.Online.Flat
open Cslib GenericRAM.Algebraic
variable {r pc T H : ℕ} {s : Source} {p : Program r} {x : Data r} {a : CPU r}
  {P : Data r → Prop}

def Preserves (s : Source) (P : Data r → Prop) : CPU r → Prop
  | .skip => True
  | .op o => ∀ x y, P x → o.eval s.width x = some y → P y
  | .seq a b | .branch _ a b => Preserves s P a ∧ Preserves s P b
  | .loop _ a | .loopUntil _ a => Preserves s P a

private def Through (s : Source) (p : Program r) (T H : ℕ) (i : ℕ) (x : Data r) :=
  ∀ t ≤ H, (run (step s p) t (i,x)).IsQueryBounded T

namespace Through
variable {i j : ℕ} {y : Data r}

private theorem mono (h : Through s p T H i x) {K : ℕ} (le : K ≤ H) :
    Through s p T K i x := fun t ht => h t (ht.trans le)

private theorem next (e : step s p (i,x) = .next (j,y)) (h : Through s p T H j y) :
    Through s p T (H+1) i x := by
  intro t ht
  cases t with
  | zero => rw [run]; exact .pure _ _
  | succ t =>
    rw [run,e]
    exact (OracleComp.isCostBounded_map_iff ..).mpr (h t (by omega))

private theorem tick (e : step s p (i,x) = .next (j,y)) (h : Through s p T H j y) :
    Through s p T H i x := (next e h).mono (Nat.le_succ _)

private theorem fault (e : step s p (i,x) = .fault) : Through s p T H i x := by
  intro t _
  cases t with
  | zero => rw [run]; exact .pure _ _
  | succ t => rw [run,e]; exact .pure _ _

private theorem path {n : ℕ} {u v : State r} (go : Path s p u v n)
    (h : Through s p T H v.1 v.2) : Through s p T H u.1 u.2 := by
  induction go using Relation.RelatesInSteps.head_induction_on with
  | hrefl => exact h
  | hhead first _ ih => exact tick first ih

private def Between (s : Source) (p : Program r) (P : Data r → Prop) (T i j : ℕ) :=
  ∀ H, (∀ z, P z → Through s p T H j z) → ∀ x, P x → Through s p T H i x

private theorem cycle {u ticks : ℕ} {again : Bool} {f : GenericRAM.Cond real r}
    (place : Cycle s p i j u f (.cpu a) again ticks)
    (body : Between s p P T j (j+a.size)) : Between s p P T i u := by
  intro H
  induction H with
  | zero =>
    intro _ x _ t ht
    rw [Nat.eq_zero_of_le_zero ht,run]
    exact .pure _ _
  | succ H ih =>
    intro done x hx
    cases e : f.eval s.width x with
    | none => exact fault (place.fault e)
    | some b =>
      by_cases test : b = again
      · subst b
        refine next (place.enter e) (body H ?_ x hx)
        intro z hz
        exact tick place.back (ih (fun d hd => (done d hd).mono (Nat.le_succ _)) z hz)
      have different : b = !again := by cases b <;> cases again <;> simp_all
      rw [different] at e
      exact path (place.exit e) (done x hx)

private theorem between (h : Preserves s P a) (place : Placed s p i (.cpu a)) :
    Between s p P T i (i+a.size) := by
  induction a generalizing i with
  | skip => exact fun _ done => done
  | op o =>
    intro H done x hx
    have fit : i+1 < 2^s.width := place.fit
    cases e : o.eval s.width x with
    | none => exact fault (op_fault place.code.head (by omega) e)
    | some y => exact tick (op place.code.head fit e) (done y (h x y hx e))
  | seq l r ihl ihr =>
    intro H done
    apply ihl h.1 place.cpuSeq.left H
    apply ihr h.2 place.cpuSeq.right H
    rw [Nat.add_assoc]
    exact done
  | branch test l r ihl ihr =>
    intro H done x hx
    have atBranch := place.cpuBranch
    cases e : test.eval s.width x with
    | none =>
      have fit := atBranch.fit
      rw [Block.size] at fit
      exact fault (branch_fault atBranch.code.head (by omega) e)
    | some b =>
      cases b with
      | true =>
        refine tick (atBranch.take e) (ihl h.1 atBranch.yes H ?_ x hx)
        rw [Block.size,Nat.add_right_comm _ 2, Nat.add_assoc,Nat.add_assoc]
        exact done
      | false =>
        refine tick (atBranch.skip e) (ihr h.2 atBranch.no H ?_ x hx)
        exact fun z hz => tick atBranch.past (done z hz)
  | loop f a ih => exact cycle place.cpuLoop.cycle (ih h place.cpuLoop.body)
  | loopUntil f a ih => exact cycle place.untilCycle (ih h place.untilCycle.body)

end Through

theorem Preserves.queryLimit (h : Preserves s P a) (place : Placed s p pc (.cpu a))
    (start : P x) (done : ∀ z, P z → QueryLimit (step s p) (pc+a.size,z) T) :
    QueryLimit (step s p) (pc,x) T := by
  intro t
  exact Through.between h place t (fun z hz n _ => done z hz n) x start t le_rfl

end RAMLib.Online.Flat

import Algorithms.Graph.Congestion.RegionLoop
import Algorithms.Machine.Algebraic.Literal

/-! Determine both child depths from their parent and the exact weight
of the right child. Equality in the shrink test permits recursion. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [FairRoutine V E]
    {G : Network V E} {ps : List (V → V)} {b k n w d : ℕ} {s : D}
    {l : Layout n} {e : V ≃ Fin n} {a : Region V b k} {xs : List (Region V b k)}
    {ys : List (V × List V)}

def shrink : Block :=
  .seq (.op (.alu .wordSub 15 ![15,1])) <| .seq (.op (.copy 23 1)) <|
  .seq (.op (.const 10 (.rational (71/72)))) <| .seq (.op (.alu .mul 10 ![10,8])) <|
  .branch (.test .lt ![10,9]) (.op (.copy 20 0)) (.op (.copy 20 15))

theorem shrink_spec {x y : ℝ} (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (depth : s.regs 15 = .inl (d+1)) (fit : d+1 < 2^w)
    (parent : s.regs 8 = .inr x) (right : s.regs 9 = .inr y) :
    ∃ t, ExecWithin w shrink s t 7 ∧ t.regs 23 = .inl 1 ∧ t.regs 15 = .inl d ∧
      t.regs 20 = .inl (if y ≤ (1-1/(36*2))*x then d else 0) ∧
      Frame (M := real) ({10,15,20,23} : Set Reg) ∅ s t := by
  have dec := exec_wordSub (dst := 15) depth one fit (by omega)
  let u := s.set 15 (.inl d)
  have flag := exec_copy (s := u) (dst := 23) (a := 1) (n := 1) one (by omega : 1 < 2^w)
  let v := u.set 23 (.inl 1)
  have literal := exec_rational (s := v) (dst := 10) w (71/72)
  have eq : ((71/72 : ℚ) : ℝ) = 1-1/(36*2) := by norm_num
  rw [eq] at literal
  let z := v.set 10 (.inr (1-1/(36*2)))
  have mul := exec_mul (s := z) (w := w) (a := 10) (b := 8) (dst := 10)
    (x := 1-1/(36*2)) (y := x) rfl parent
  let t := z.set 10 (.inr ((1-1/(36*2))*x))
  have test := lt_eval (s := t) (a := 10) (b := 9) (x := (1-1/(36*2))*x) (y := y) w rfl right
  let next := if y ≤ (1-1/(36*2))*x then d else 0
  have select : ExecWithin (M := real) w (.branch (.test .lt ![10,9]) (.op (.copy 20 0)) (.op (.copy 20 15)))
      t (t.set 20 (.inl next)) 3 := by
    by_cases h : y ≤ (1-1/(36*2))*x
    · rw [show next = d from ite_eq_left h]
      exact ⟨3,le_rfl,.branch_neg (test.trans (congrArg some (decide_eq_false (not_lt.mpr h)))) (exec_copy (n := d) rfl (by omega))⟩
    rw [show next = 0 from ite_eq_right h]
    exact ⟨2,by decide,.branch_pos (test.trans (congrArg some (decide_eq_true (lt_of_not_ge h))))
      (exec_copy (n := 0) zero (Nat.two_pow_pos w))⟩
  have run : ExecWithin w shrink s (t.set 20 (.inl next)) 7 :=
    dec.within.seq (flag.within.seq (literal.within.seq (mul.within.seq select)))
  exact ⟨_,run,rfl,rfl,by simp [Data.set,next],Frame.scratch run _ (by decide)⟩

theorem Active.keep {t : D} (h : Active l e a xs ys s)
    (fr : Frame (M := real) ({10,15,20,23} : Set Reg) ∅ s t) :
    Active l e a xs ys t := by
  refine ⟨h.data.keep ?_ (fun j _ _ => congrFun fr.mem_eq j),
    Stack.Records.keep h.tail (fr.reg 17 (by decide)) (fun j _ _ => congrFun fr.mem_eq j),
    (fr.reg 2 (by decide)).trans h.len⟩
  intro i hi
  apply fr.reg
  simp at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def selected (G : Network V E) (ps : List (V → V)) (A : Finset V) (draw : Draw V b k) :=
  G.trim ps b A (G.sample ps b k A draw)

structure Weighed (G : Network V E) (ps : List (V → V)) (a : Region V b k) (s : D) : Prop where
  depth : s.regs 15 = .inl a.remaining
  zero : s.regs 11 = .inr 0
  parent : s.regs 8 = .inr (G.weight (last id ps) a.vertices)

structure Marked (G : Network V E) (ps : List (V → V)) (l : Layout n) (e : V ≃ Fin n)
    (A : Finset V) (draw : Draw V b k) (s : D) : Prop where
  base : s.regs 6 = .inl l.mask
  mask : ∀ v ∈ A, s.mem (l.mask+(e v).val) = .inr (if v ∈ selected G ps A draw then 1 else 0)

structure Divided (G : Network V E) (ps : List (V → V)) (l : Layout n) (e : V ≃ Fin n)
    (A : Finset V) (draw : Draw V b k) (s : D) : Prop extends Marked G ps l e A draw s where
  right : s.regs 9 = .inr (G.weight (last id ps) (A \ selected G ps A draw))

theorem decide_split {A : Finset V} {tape : Fin (d+1) → Draw V b k}
    (h : Active l e (Region.mk (d+1) A tape) xs ys s) (fit : d+1 < 2^w)
    (nz : G.weight (last id ps) A ≠ 0) (wt : Weighed G ps (Region.mk (d+1) A tape) s)
    (split : Divided G ps l e A (tape 0) s) :
    ∃ t, ExecWithin w shrink s t 7 ∧ Active l e (Region.mk (d+1) A tape) xs ys t ∧
      Answer G ps l e (Region.mk (d+1) A tape) t ∧ t.mem = s.mem := by
  obtain ⟨t,run,flag,dl,dr,frame⟩ := shrink_spec h.data.zero h.data.one wt.depth fit wt.parent split.right
  refine ⟨t,run,h.keep frame,?_,frame.mem_eq⟩
  simp only [Answer,expandRegion,ite_eq_right nz]
  have sub : selected G ps A (tape 0) ⊆ A := G.trim_subset ps b sdiff_subset
  let B := selected G ps A (tape 0)
  have mask (v) (hv : v ∈ A) := (congrFun frame.mem_eq _).trans (split.mask v hv)
  have base := (frame.reg 6 (by decide)).trans split.base
  have zero := (frame.reg 11 (by decide)).trans wt.zero
  change t.regs 20 = .inl (if G.weight (last id ps) (A \ B) ≤
    (1-1/(36*2))*G.weight (last id ps) A then d else 0) at dr
  by_cases red : G.reduced (last id ps) A (A \ B) 2
  · have yes := red
    unfold reduced at yes
    rw [ite_eq_left yes] at dr
    unfold B selected at red
    rw [ite_eq_left red]
    exact Decision.split _ _ flag sub rfl dl dr base zero mask
  have no := red
  unfold reduced at no
  rw [ite_eq_right no] at dr
  unfold B selected at red
  rw [ite_eq_right red]
  exact Decision.split _ _ flag sub rfl dl dr base zero mask

end GraphAlgorithms.Congestion.Network.Traversal

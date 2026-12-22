import Algorithms.Matrix.Order.Threshold

/-! Weighted order statistics on the same two vectors as the matrix kernels. Read the permutation directly out of the tournament. -/
namespace MatrixAlgorithms.Tournament
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n p q z w : ℕ} {s t : D} {xs : List (Fin n)} {x d : Vec n} {a : ℝ}

def weighted : Block :=
  .seq sort (.seq (.op (.const 20 (.rational 0))) untilWeight)

def weightedTime (n : ℕ) := sortTime n + (1+(9*n+2))

theorem sorted_order (π : Equiv.Perm (Fin n)) :
    (List.ofFn π).Nodup ∧ (List.ofFn π).toFinset = Finset.univ := by
  constructor
  · rw [List.Nodup,List.pairwise_ofFn]
    exact fun i j lt => π.injective.ne lt.ne
  ext i
  simp [List.mem_ofFn,π.surjective i]

theorem sort_keep (run : ExecWithin w sort s t (sortTime n)) (j : Reg) (hj : 17 ≤ j.val) :
    t.regs j = s.regs j := by
  apply Frame.reg_of_untouched run
  intro o ho eq
  have small := List.all_eq_true.mp
    (show sort.ops.all (fun op => (Frame.destination op).all fun i => decide (i.val < 17))
      by decide) o ho
  simp [eq,show ¬j.val < 17 by omega] at small

theorem weighted_spec (h : Input w n q p s) (keys : Holds s q x) (mass : Holds s z d)
    (base : s.regs 17 = .inl z) (left : z+n ≤ p) (target : s.regs 18 = .inr a)
    (nn : ∀ i, 0 ≤ d i) (pos : 0 < a) (fit : a ≤ ∑ i, d i) :
    ∃ t, ExecWithin w weighted s t (weightedTime n) ∧
      t.regs 19 = .inr (Order.quantile x d Finset.univ a).1 ∧
      (∀ j : Reg, j ∈ [0,1,2,7,17] ∨ 21 ≤ j.val → t.regs j = s.regs j) ∧
      Outside s t p (4*n+1) := by
  obtain ⟨u,run,env,π,mono,ranks⟩ := sort_spec h keys
  have safe := h.safe
  have room := h.room
  have untouched := sort_keep run
  let m := u.set 20 (.inr 0)
  let xs := List.ofFn π
  have len : xs.length = n := List.length_ofFn
  have init : Scanning x d w p q z xs a m := by
    refine ⟨env.one,env.order,env.keys,(untouched 17 (by decide)).trans base,
      (untouched 18 (by decide)).trans target,rfl,?_,?_,ranks.slice,by omega,by omega,by omega⟩
    · exact fun i => (env.frame _ (.inl (by omega))).trans (keys i)
    exact fun i => (env.frame _ (.inl (by omega))).trans (mass i)
  obtain ⟨nd,all⟩ := sorted_order π
  obtain ⟨t,read,answer⟩ := init.scan nd pos (by unfold xs; rwa [all])
  have sorted : xs.Pairwise (fun i j => x i ≤ x j) :=
    List.pairwise_ofFn.mpr (fun _ _ lt => mono lt.le)
  rw [Order.reach_quantile x d nd all sorted (fun i _ => nn i) pos fit] at answer
  rw [len] at read
  have scan : ExecWithin (M := real) w (.seq (.op (.const 20 (.rational 0))) untilWeight) u t
      (1+(9*n+2)) := exec_zero.within.seq read
  have fr := Frame.scratch scan {4,8,9,10,18,19,20} (by decide)
  refine ⟨t,run.seq scan,answer,?_,fun i hi => (congrFun fr.mem_eq i).trans (env.frame i hi)⟩
  intro j hj
  have free := (show ∀ j : Reg, j ∈ [0,1,2,7,17] ∨ 21 ≤ j.val →
    j ∉ ({4,8,9,10,18,19,20} : Set Reg) by decide) j hj
  rw [fr.reg j free]
  simp at hj
  rcases hj with ((rfl|rfl|rfl|rfl|rfl)|high)
  · exact env.zero.trans h.zero.symm
  · exact env.one.trans h.one.symm
  · exact env.len.trans h.len.symm
  · exact env.keys.trans h.keys.symm
  · exact untouched _ (by decide)
  exact untouched _ (by omega)

end
end MatrixAlgorithms.Tournament

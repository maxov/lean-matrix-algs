import MatrixAlgorithms.Sort
import MatrixAlgorithms.RowMajor
import RAMLib.GenericRAM.Scratch

/-! The upper median, including ties. An empty row yields zero. -/
namespace MatrixAlgorithms.Tournament
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n m p q w r : ℕ} {s t : D} {A : Dense.Mat m n}

def middle (x : List ℝ) :=
  let ys := x.mergeSort (fun a b => decide (a ≤ b))
  if h : ys.length / 2 < ys.length then ys[ys.length/2] else 0

theorem sorted_middle {x : Vec n} {π : Equiv.Perm (Fin n)} (pos : 0 < n)
    (h : Monotone (x ∘ π)) : middle (List.ofFn x) = x (π ⟨n/2,by omega⟩) := by
  let ys := (List.ofFn x).mergeSort (fun a b => decide (a ≤ b))
  have sorted : ys.Pairwise (· ≤ ·) := by
    have pair := List.pairwise_mergeSort (le := fun a b : ℝ => decide (a ≤ b))
      (by intro a b c; simp; exact le_trans)
      (by intro a b; simp; exact le_total a b) (List.ofFn x)
    simpa [ys] using pair
  have eq : ys = List.ofFn (x ∘ π) :=
    ((List.mergeSort_perm _ _).trans (π.ofFn_comp_perm x).symm).eq_of_pairwise'
      sorted (List.pairwise_ofFn.mpr (fun _ _ lt => h lt.le))
  unfold middle
  dsimp only
  unfold ys at eq
  rw [eq]
  simp [show n/2 < n by omega]

def takeMiddle : Block := .seq (.op (.alu .wordDiv 8 ![2,9])) <|
  .seq (loadAt 8 10 4 8) (loadAt 8 10 7 8)

theorem takeMiddle_spec {x : Vec n} {π : Equiv.Perm (Fin n)}
    (h : Header w n q p s) (data : Holds s q x) (pos : 0 < n)
    (mono : Monotone (x ∘ π)) (ranks : Ranks p π s) :
    ∃ t, Exec w takeMiddle s t 5 ∧ t.regs 8 = .inr (middle (List.ofFn x)) := by
  have room := h.room
  have sep := h.safe
  let i : Fin n := ⟨n/2,by omega⟩
  rw [sorted_middle pos mono]
  exact ⟨_,thenDo 4 (exec_wordDiv h.len h.two (by omega) h.wide (by decide)) <|
    thenDo 2 (exec_loadWordAt (a := p) (i := i.val) (by exact h.order)
      rfl (by omega) ((π i).isLt.trans (by omega)) (ranks.vertex i))
      (exec_loadFieldAt (a := q) (i := (π i).val) (by exact h.keys)
        rfl (by omega) (data (π i))),rfl⟩

def median : Block :=
  .branch (belowLength 0 2) (.seq sort takeMiddle) (.op (.const 8 (.rational 0)))

abbrev Stable (j : Reg) := j.val ≤ 2 ∨ j = 4 ∨ j = 7 ∨ 17 ≤ j.val

theorem median_spec {x : Vec n} (h : Input w n q p s) (data : Holds s q x) :
    ∃ t, ExecWithin w median s t (sortTime n+6) ∧ t.regs 8 = .inr (middle (List.ofFn x)) ∧
      (∀ j, Stable j → t.regs j = s.regs j) ∧ Outside s t p (4*n+1) := by
  have room := h.room
  have cmp := wordLt_eval (Nat.two_pow_pos w) (by omega : n < 2^w) h.zero h.len
  by_cases pos : 0 < n
  · obtain ⟨d,run,env,π,mono,ranks⟩ := sort_spec h data
    obtain ⟨t,read,ans⟩ := takeMiddle_spec env.toHeader
      (x := x) (fun i => (env.frame _ (.inl (by have := h.safe; omega))).trans (data i))
      pos mono ranks
    have f := Frame.scratch read.within {8,10} (by decide)
    obtain ⟨b,le,exec⟩ := run.seq read.within
    refine ⟨_,⟨b+1,by omega,.branch_pos (cmp.trans (by simp [pos])) exec⟩,ans,?_,
      fun i hi => (congrFun f.mem_eq i).trans (env.frame i hi)⟩
    intro j hj
    have ne := (show ∀ j : Reg, Stable j → j ∉ ({8,10} : Set Reg) by decide) j hj
    rw [f.reg j ne]
    rcases hj with h₀|rfl|rfl|high
    · have j3 : j = 0 ∨ j = 1 ∨ j = 2 := (show ∀ j : Reg, j.val ≤ 2 → j = 0 ∨ j = 1 ∨ j = 2 by decide) j h₀
      rcases j3 with rfl|rfl|rfl
      · exact env.zero.trans h.zero.symm
      · exact env.one.trans h.one.symm
      exact env.len.trans h.len.symm
    · exact env.order.trans h.order.symm
    · exact env.keys.trans h.keys.symm
    apply Frame.reg_of_untouched run
    intro o ho eq
    have small := List.all_eq_true.mp
      (show sort.ops.all (fun op => (Frame.destination op).all fun i => decide (i.val < 17))
        by decide) o ho
    simp [eq,show ¬j.val < 17 by omega] at small
  have e : n = 0 := by omega
  subst n
  exact ⟨_,⟨3,by omega,.branch_neg (cmp.trans (by simp)) exec_zero⟩,by simp [middle,Data.set],
    fun j hj => Function.update_of_ne
      ((show ∀ j : Reg, Stable j → j ≠ 8 by decide) j hj) _ _,fun _ _ => rfl⟩

end
end MatrixAlgorithms.Tournament

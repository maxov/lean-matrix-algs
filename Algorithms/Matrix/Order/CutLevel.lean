import Algorithms.Matrix.Order.CutStep

/-! Return the separating key for the first negative prefix of the sorted levels. -/
namespace MatrixAlgorithms.Tournament
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n p q z w : ℕ} {s t : D} {xs : List (Fin n)} {x d : Vec n} {a : ℝ}

def cutLevel : Block :=
  .seq sort <| .seq (.op (.alu .wordAdd 21 ![4,2])) <|
    .seq (.op (.const 18 (.rational 0))) <| .seq (.op (.const 20 (.rational 0))) <|
    .seq (.op (.const 22 (.rational 0))) scanCut

def cutTime (n : ℕ) := sortTime n + (4+(14*n+2))

theorem cutLevel_spec (h : Input w n q p s) (keys : Holds s q (-x)) (mass : Holds s z d)
    (base : s.regs 17 = .inl z) (left : z+n ≤ p) :
    ∃ t, ExecWithin w cutLevel s t (cutTime n) ∧
      (∃ π : Equiv.Perm (Fin n), Monotone ((-x) ∘ π) ∧
        t.regs 22 = .inr (-Order.cutoff x d (List.ofFn π) 0 0)) ∧ Outside s t p (4*n+1) := by
  obtain ⟨u,run,env,π,mono,ranks⟩ := sort_spec h keys
  have safe := h.safe
  have room := h.room
  let m := (((u.set 21 (.inl (p+n))).set 18 (.inr 0)).set 20 (.inr 0)).set 22 (.inr 0)
  let xs := List.ofFn π
  have len : xs.length = n := List.length_ofFn
  have init : Scanning (-x) d w p q z xs (-0) m := by
    rw [neg_zero]
    refine ⟨env.one,env.order,env.keys,(sort_keep run 17 (by decide)).trans base,
      rfl,rfl,?_,?_,ranks.slice,by omega,by omega,by omega⟩
    · exact fun i => (env.frame _ (.inl (by omega))).trans (keys i)
    exact fun i => (env.frame _ (.inl (by omega))).trans (mass i)
  obtain ⟨t,read,answer⟩ := init.cut (c := 0) (by rw [len]; rfl) (by rw [neg_zero]; rfl)
  rw [len] at read
  have add := exec_wordAdd (dst := 21) env.order env.len (by omega : p+n < 2^w)
  have scan : ExecWithin (M := real) w
      (.seq (.op (.alu .wordAdd 21 ![4,2])) <| .seq (.op (.const 18 (.rational 0))) <|
       .seq (.op (.const 20 (.rational 0))) <| .seq (.op (.const 22 (.rational 0))) scanCut)
      u t (4+(14*n+2)) := by
    rw [show 4+(14*n+2) = 1+(1+(1+(1+(14*n+2)))) by omega]
    exact add.within.seq (exec_zero.within.seq (exec_zero.within.seq (exec_zero.within.seq read)))
  have fr := Frame.scratch scan {4,8,9,10,18,19,20,21,22,23} (by decide)
  exact ⟨t,run.seq scan,⟨π,mono,answer⟩,fun i hi =>
    (congrFun fr.mem_eq i).trans (env.frame i hi)⟩

end
end MatrixAlgorithms.Tournament

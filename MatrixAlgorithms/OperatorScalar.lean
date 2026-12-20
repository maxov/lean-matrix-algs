import MatrixAlgorithms.Shared

/-! Scalar clients of an arbitrary stored operator. The left operand
can be y or the product itself. The product survives the final store. -/
namespace MatrixAlgorithms.Shared
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel Operator
noncomputable section

variable {F : Shape} (op : Family F) (squared : Bool)

def scalar (z : Request F) :=
  let v := op.action z.a z.x
  dotProduct (if squared then v else z.y) v

def scalarProgram (code : Block) (squared : Bool) : Block :=
  .seq (prepare true) <| .seq (call code) <|
    .seq (point 14 22 (if squared then 22 else 20)) (.seq dot (.op (.store 19 11)))

theorem scalar_spec {w : ℕ} {s : D} {z : Request F} (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 ((requestEnc op).encode z))
    (room : z.limit op+2+z.m < 2^w) :
    ∃ t, ExecWithin w (scalarProgram op.code squared) s t (op.cost z.a z.x + 9*z.m+24) ∧
      slice 19 encReal w (scalar op squared z) t ∧
      Holds t (z.limit op+2) (op.action z.a z.x) ∧ Outside s t (z.limit op) (2+z.m) := by
  obtain ⟨d,e,start,run,h,_,tmp,v,y,rest⟩ := product op (reuse := true) zero stored room
  let p := if squared then z.limit op+2 else z.right
  have ptr : e.regs (if squared then 22 else 20) = .inl p := by
    cases squared
    · exact h.rhs
    · exact tmp
  have lhs : Holds e p (if squared then op.action z.a z.x else z.y) := by
    cases squared
    · exact y
    · exact v
  have fit : p+z.m < 2^w := by
    have le : z.right ≤ z.limit op := by unfold Request.limit Request.base; omega
    unfold p; split <;> omega
  obtain ⟨f,move,bound,r,l,saved,mem⟩ := point_spec h.toHeader h.rows tmp ptr
    (by decide) (by cases squared <;> decide) (by omega : z.m < 2^w)
    (by simp [extra]; omega) (by omega)
  obtain ⟨g,inner,acc,keep,eq⟩ := dot_spec (y := op.action z.a z.x)
    (x := if squared then op.action z.a z.x else z.y)
    bound l r (by omega : z.m < 2^w) fit.le room.le
    (fun i => (congrFun mem _).trans (lhs i)) (fun i => (congrFun mem _).trans (v i))
  have ret := (keep 19 (by decide)).trans ((saved 19 (by decide)).trans h.next)
  have store := Exec.store (k := w) (x := g) (addr := 19) (src := 11) (a := z.limit op)
    (by simp [real,model,address,ret,show z.limit op < 2^w by omega])
    (by simp [real,model,admissible,acc])
  refine ⟨_, (start.within.seq (run.seq (move.within.seq (inner.seq store.within)))).mono
    (by omega),⟨z.limit op,ret,by omega,?_,?_,?_⟩,?_,?_⟩
  · rw [encField_encode,List.length_singleton]; omega
  · simp [OutputsSlice,Data.write,acc,scalar]
  · simp [admissible]
  · intro i
    exact (Function.update_of_ne (by omega : z.limit op+2+i.val ≠ z.limit op) _ _).trans
      ((congrFun (eq.trans mem) _).trans (v i))
  intro i hi
  exact (Function.update_of_ne (by omega : i ≠ z.limit op) _ _).trans
    ((congrFun (eq.trans mem) _).trans (rest i (by simp [extra]; omega)))

theorem scalar_work {c : ℕ} {size : Request F → ℕ}
    (pc : (scalarProgram op.code squared).size < 2^8) (pos : 0 < c)
    (bound : ∀ z, op.cost z.a z.x + 9*z.m+25 ≤ c*(size z+1)) :
    UniformComputableInO (requestEnc op) encReal (scalar op squared) size (· + 1)
      (fun z w => Cslib.WordRAM.logWidth 8 (z.limit op) ≤ w) := by
  have spec : Realizes (scalarProgram op.code squared)
      (fun w z s => s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 ((requestEnc op).encode z) ∧
        z.limit op+2+z.m < 2^w)
      (slice 19 encReal) (scalar op squared) (fun z => op.cost z.a z.x+9*z.m+24)
      (fun _ _ => True) := by
    rintro w z s ⟨zero,stored,room⟩
    obtain ⟨t,run,out,_⟩ := scalar_spec op squared zero stored room
    exact ⟨t,run,out,trivial⟩
  apply spec.workAt pc pos _ bound
  intro z w hw _
  have := (space_of_width hw).2
  exact ⟨rfl,initial_slice _,by unfold Request.limit Request.base at *; omega⟩

end
end MatrixAlgorithms.Shared

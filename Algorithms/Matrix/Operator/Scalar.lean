import Algorithms.Matrix.Operator.Shared

/-! Scalar clients of an arbitrary stored operator. The left operand
can be y or the product itself. The product survives the final store. -/
namespace MatrixAlgorithms.Shared
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel Operator
noncomputable section

variable {F : Shape} (op : Family F) (squared : Bool)

def scalar (z : Request F) :=
  let v := op.action z.a z.x
  dotProduct (if squared then v else z.y) v

def finishDot (lhs : Reg) : Block :=
  .seq (point 14 22 lhs) (.seq dot (.op (.store 19 11)))

theorem finishDot_spec {w m p u q : ℕ} {s : D} {lhs : Reg} {x y : Vec m}
    (h : Header s m) (ret : s.regs 19 = .inl p) (left : s.regs lhs = .inl u) (live : Live lhs)
    (right : s.regs 22 = .inl q) (px : u+m < 2^w) (py : q+m < 2^w) (room : p < 2^w)
    (hx : Holds s u x) (hy : Holds s q y) :
    ∃ t, ExecWithin w (finishDot lhs) s t (9*m+8) ∧
      slice 19 encReal w (dotProduct x y) t ∧ Outside s t p 1 := by
  obtain ⟨f,move,bound,r,l,saved,mem⟩ := point_spec h h.rows right left
    (by decide) live (by omega : m < 2^w) (by omega) (by omega)
  obtain ⟨g,inner,acc,keep,eq⟩ := dot_spec (x := x) (y := y) bound l r
    (by omega : m < 2^w) px.le py.le
    (fun i => (congrFun mem _).trans (hx i)) (fun i => (congrFun mem _).trans (hy i))
  have addr := (keep 19 (by decide)).trans ((saved 19 (by decide)).trans ret)
  have store := Exec.store (k := w) (x := g) (addr := 19) (src := 11) (a := p)
    (by simp [real,model,address,addr,room])
    (by simp [real,model,admissible,acc])
  refine ⟨_,(move.within.seq (inner.seq store.within)).mono (by omega),
    ⟨p,addr,room,?_,?_,?_⟩,?_⟩
  · rw [encField_encode,List.length_singleton]; omega
  · simp [OutputsSlice,Data.write,acc]
  · simp [admissible]
  · intro i hi
    exact (Function.update_of_ne (by omega : i ≠ p) _ _).trans (congrFun (eq.trans mem) _)

def scalarProgram (code : Block) (squared : Bool) : Block :=
  .seq (prepare true) <| .seq (call code) (finishDot (if squared then 22 else 20))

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
  obtain ⟨t,done,out,frame⟩ := finishDot_spec h.toHeader h.next ptr (by cases squared <;> decide)
    tmp fit room (by omega) lhs v
  exact ⟨_,(start.within.seq (run.seq done)).mono (by omega),out,
    fun i => (frame _ (by omega)).trans (v i),
    fun i hi => (frame _ (by omega)).trans (rest _ (by simp [extra]; omega))⟩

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

import Applications.Cut.Nonuniform.Projection.Input

/-! One initialized program returns a projected row followed by the
flat squared-distance matrix, with one length word for the whole vector. -/
namespace SC.Project
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n m w p q r i t : ℕ} {s a b : Scores.State} {v : Fin n → Fin m → ℚ}
    {e : Fin m → Bool} {x y : Fin n}

def program : Block :=
  .seq header <| .seq project <| .seq measure (.op (.store 10 11))

def answer (a : Input) := List.ofFn (Fin.append (projection a.v a.e)
  (flat (Matrix.of (distances a.v))))

def budget (a : Input) := 13+(projCost a.n a.m+(distCost a.n a.m+1))
def size (a : Input) := volume a.n a.m+a.n*a.n*a.m

def entry : Rep Q 28 Input := fun w a s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (encoding.encode a) ∧ volume a.n a.m < 2^w

theorem realizes : Realizes program entry (slice 10 Rational.vector) answer budget
    (fun _ _ => True) := by
  rintro w a s ⟨zero,cells,fit⟩
  obtain ⟨b,head,h,g,dst,len,out,ptr,num⟩ := header_spec a zero cells fit
  unfold volume at fit
  obtain ⟨c,proj,l,f,v⟩ := project_spec h g dst (by omega)
    (Or.inl (by unfold result tape; omega)) (Or.inl (by unfold result; omega))
  have hc := h.frame l f (Or.inl (by unfold result tape; omega))
  obtain ⟨d,dist,k,r,t⟩ := measure_spec hc ((l 8 (by decide)).trans len)
    ((l 9 (by decide)).trans out) fit (Or.inl (by unfold result tape; omega))
  have ret := (k 10 (by decide)).trans ((l 10 (by decide)).trans ptr)
  have size := (k 11 (by decide)).trans ((l 11 (by decide)).trans num)
  have write := Exec.store (k := w) (x := d) (addr := 10) (src := 11) (a := result a.m a.n)
    (by simp [address,ret,show result a.m a.n < 2^w by omega])
    (by simp [admissible,size,show a.n+a.n*a.n < 2^w by omega])
  refine ⟨_,(head.seq (proj.seq (dist.seq write))).within,vectorResult ret (by omega) ?_ ?_,trivial⟩
  · simp [Data.write,size]
  · intro u
    simp only [Data.write,Function.update_of_ne
      (show result a.m a.n+1+u.val ≠ result a.m a.n by omega)]
    induction u using Fin.addCases with
    | left i =>
      rw [Fin.append_left,Fin.val_castAdd]
      exact (r _ (by omega)).trans (v.cell i)
    | right j =>
      rw [Fin.append_right,Fin.val_natAdd,← Nat.add_assoc]
      exact t.cell j

theorem time (a : Input) : budget a+1 =
    21+a.n*(14*a.m+9)+a.n^2*(15*a.m+9) := by
  unfold budget projCost distCost
  ring

theorem pc : program.size < 2^8 := by decide

theorem work : UniformComputableInOLogWord encoding Rational.vector answer size (·+1) := by
  apply realizes.work (by decide) pc (by decide : 0 < 21)
  · intro a w hw _
    have h := (MatrixAlgorithms.space_of_width (N := size a) hw).2
    unfold size at h
    exact ⟨rfl,State.outputsSlice_initList _ _ rfl,by omega⟩
  · intro a
    rw [time,size,volume,result,tape]
    ring_nf
    omega

theorem execute (a : Input) (hw : 8 ≤ w) (fit : volume a.n a.m < 2^w) :
    ∃ t, ExecutesSlice w (program.program 10) (.initList (.inl 0) (encoding.encode a))
      (Rational.vector.encode (answer a)) t ∧ t ≤ budget a+1 :=
  realizes.executesSlice (a := a) (s := (State.initList (M := Q) (.inl 0) (encoding.encode a)).data)
    ⟨rfl,State.outputsSlice_initList _ _ rfl,fit⟩ (pc.trans_le (Nat.pow_le_pow_right (by decide) hw))

end SC.Project

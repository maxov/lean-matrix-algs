import Algorithms.Laplacian.Factor.Storage.Rows.Storage

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {N B p w i : ℕ} {s t : D} {H l : Bag N} {x y : Fin N} {e : Edge N}

theorem Row.other_row (h : Row B p x l s) (cap : l.length ≤ B) (ne : x ≠ y)
    (hi : i < B) (f : Frame Scratch (points p B y i) s t) : Row B p x l t := by
  have diff : x.val ≠ y.val := mt Fin.ext ne
  have lt := below y hi
  have mid : values p N B = ids p N+N*B := rfl
  have start : ids p N = p+N := rfl
  refine ⟨(f.mem _ ?_).trans h.len,?_⟩
  · simp only [points,Set.mem_insert_iff,Set.mem_singleton_iff]
    omega
  intro j hj
  have lt' := below x (hj.trans_le cap)
  have a : addr x j ≠ addr y i := fun eq => ne (addr_unique x y _ _ eq).1
  obtain ⟨u,v⟩ := h.cells j hj
  refine ⟨(f.mem _ ?_).trans u,(f.mem _ ?_).trans v⟩ <;>
    simp only [points,Set.mem_insert_iff,Set.mem_singleton_iff] <;> omega

theorem preserve (hi : i < B) (f : Frame Scratch (points p B x i) s t) :
    Outside s t p (stop p N B-p) := by
  have lt := below x hi
  intro j hj
  apply f.mem
  simp only [points,Set.mem_insert_iff,Set.mem_singleton_iff]
  unfold stop values ids at *
  omega

structure EdgeRegs (e : Edge N) (s : D) : Prop where
  a : s.regs 8 = .inl e.a.val
  b : s.regs 9 = .inl e.b.val
  wt : s.regs 10 = .inr e.w

theorem Pointers.keep {W : Set ℕ} (h : Pointers N B p s) (f : Frame Scratch W s t) :
    Pointers N B p t :=
  ⟨(f.reg 1 (by decide)).trans h.one,(f.reg 20 (by decide)).trans h.lengths,
    (f.reg 21 (by decide)).trans h.labels,(f.reg 22 (by decide)).trans h.weights,
    (f.reg 23 (by decide)).trans h.dim⟩

def append : Block :=
  .branch (.test .wordEq ![8,9]) .skip (.seq (deposit 8 9) (deposit 9 8))

theorem append_spec (ptr : Pointers N B p s) (rows : Rows B p H s) (edge : EdgeRegs e s)
    (cap : H.length < B) (fit : stop p N B < 2^w) :
    ∃ t, ExecWithin w append s t 24 ∧ Rows B p (H++[e]) t ∧
      (∀ j ∉ Scratch, t.regs j = s.regs j) ∧ Outside s t p (stop p N B-p) := by
  have bound (x : Fin N) := (count_le H x).trans_lt cap
  have wide : N < 2^w := by unfold stop values ids at fit; omega
  have cmp : (Cond.test (M := real) .wordEq ![8,9]).eval w s =
      some (decide (e.a = e.b)) := by
    simp [Cond.eval,real,model,evalTest,admissible,Fin.forall_fin_two,edge.a,edge.b,
      e.a.isLt.trans wide,e.b.isLt.trans wide,Fin.ext_iff]
  by_cases eq : e.a = e.b
  · refine ⟨s,⟨1,by decide,.branch_pos (cmp.trans (by simp [eq])) .skip⟩,
      fun j => ?_,fun _ _ => rfl,fun _ _ => rfl⟩
    simpa [star,touches,eq] using rows j
  have first : s.regs 9 = .inl (other e.a e).val := by simpa [other] using edge.b
  obtain ⟨d,r,l,f⟩ := deposit_spec ptr (rows e.a) (bound e.a) fit edge.a first edge.wt
    (by decide) (by decide)
  have second : d.regs 8 = .inl (other e.b e).val := by
    simpa [other,Ne.symm eq] using (f.reg 8 (by decide)).trans edge.a
  have b := (rows e.b).other_row (bound _).le (Ne.symm eq) (bound e.a) f
  obtain ⟨t,r',l',f'⟩ := deposit_spec (ptr.keep f) b (bound e.b) fit
    ((f.reg 9 (by decide)).trans edge.b) second ((f.reg 10 (by decide)).trans edge.wt)
    (by decide) (by decide)
  refine ⟨_,⟨24,le_rfl,.branch_neg (cmp.trans (by simp [eq])) (r.seq r')⟩,
    fun j => ?_,fun j hj => (f'.reg j hj).trans (f.reg j hj),
    fun j hj => (preserve (bound _) f' j hj).trans (preserve (bound _) f j hj)⟩
  by_cases a : j = e.a
  · subst j
    have ok := l.other_row (by simpa using bound e.a) eq (bound _) f'
    simpa [star,touches,eq] using ok
  by_cases b : j = e.b
  · subst j
    simpa [star,touches,eq] using l'
  have old := ((rows j).other_row (bound _).le a (bound _) f).other_row
    (bound _).le b (bound _) f'
  simpa [star,touches,a,b] using old

end
end GraphAlgorithms.Elim.Incidence.Machine

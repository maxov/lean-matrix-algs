import Algorithms.Laplacian.Factor.Storage.Rows.Append
import Algorithms.Machine.Algebraic.Order

/-! Each positive conductance contributes r copies in list order. -/
namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {w n m r N B p : ℕ} {s t : D} {H : Bag N} {e : Edge N}
  {G : Graph n m} {d : Vec n}

def replicate : Block :=
  .seq (.op (.const 4 (.word 0))) <|
  .loop (belowLength 4 16) (.seq append (.op (.alu .wordAdd 4 ![4,1])))

abbrev Rest (j : Reg) := j ≠ 4 ∧ j ∉ Scratch

theorem replicate_spec (ptr : Pointers N B p s) (rows : Rows B p H s) (edge : EdgeRegs e s)
    (count : s.regs 16 = .inl r) (cap : H.length+r ≤ B) (fit : stop p N B < 2^w) :
    ∃ t, ExecWithin w replicate s t (3+27*r) ∧ Rows B p (H++List.replicate r e) t ∧
      (∀ j, Rest j → t.regs j = s.regs j) ∧ Outside s t p (stop p N B-p) := by
  have wide : r < 2^w := by
    have := Nat.le_mul_of_pos_left B (Nat.zero_lt_of_lt e.a.isLt)
    unfold stop values at fit
    omega
  let I (i : ℕ) (d : D) := d.regs 4 = .inl i ∧ Rows B p (H++List.replicate i e) d ∧
    (∀ j, Rest j → d.regs j = s.regs j) ∧ Outside s d p (stop p N B-p)
  have init : I 0 (s.set 4 (.inl 0)) := by
    refine ⟨rfl,?_,fun j hj => Function.update_of_ne hj.1 _ _,fun _ _ => rfl⟩
    rw [List.replicate_zero,List.append_nil]
    exact fun j => ⟨(rows j).len,(rows j).cells⟩
  let body : Block := .seq append (.op (.alu .wordAdd 4 ![4,1]))
  have step (i d) (h : I i d) (hi : i < r) : ∃ t, ExecWithin w body d t 25 ∧ I (i+1) t := by
    obtain ⟨cur,old,keep,mem⟩ := h
    have pd : Pointers N B p d :=
      ⟨(keep 1 (by decide)).trans ptr.one,(keep 20 (by decide)).trans ptr.lengths,
       (keep 21 (by decide)).trans ptr.labels,(keep 22 (by decide)).trans ptr.weights,
       (keep 23 (by decide)).trans ptr.dim⟩
    have ed : EdgeRegs e d := ⟨(keep 8 (by decide)).trans edge.a,
      (keep 9 (by decide)).trans edge.b,(keep 10 (by decide)).trans edge.wt⟩
    obtain ⟨u,run,out,f,rest⟩ := append_spec pd old ed
      (by rw [List.length_append,List.length_replicate]; omega) fit
    have inc := exec_wordAdd (dst := 4) ((f 4 (by decide)).trans cur)
      ((f 1 (by decide)).trans pd.one) (by omega : i+1 < 2^w)
    refine ⟨_,run.seq inc.within,rfl,?_,fun j hj =>
      (Function.update_of_ne hj.1 _ _).trans ((f j hj.2).trans (keep j hj)),
      fun j hj => (rest j hj).trans (mem j hj)⟩
    rw [List.replicate_add,List.replicate_one,← List.append_assoc]
    exact fun j => ⟨(out j).len,(out j).cells⟩
  obtain ⟨t,run,_,out,f,mem⟩ := scan 4 16 wide I
    (fun _ _ h => ⟨h.1,(h.2.2.1 16 (by decide)).trans count⟩) init step
  rw [show 3+27*r = 1+(r*(25+2)+2) by omega]
  exact ⟨_,(exec_word (Nat.two_pow_pos w)).within.seq run,out,f,mem⟩

def place : Block := .branch (.test .lt ![18,10]) replicate .skip

theorem place_spec {A : Graph N m} (i : Fin m) (hr : 0 < r) (ptr : Pointers N B p s)
    (rows : Rows B p H s) (src : s.regs 8 = .inl (A.src i).val)
    (dst : s.regs 9 = .inl (A.dst i).val) (wt : s.regs 10 = .inr (A.weight i / r))
    (zero : s.regs 18 = .inr 0) (count : s.regs 16 = .inl r)
    (cap : H.length+r ≤ B) (fit : stop p N B < 2^w) :
    ∃ t, ExecWithin w place s t (4+27*r) ∧ Rows B p (H++copies A r hr i) t ∧
      (∀ j, Rest j → t.regs j = s.regs j) ∧ Outside s t p (stop p N B-p) := by
  have cmp := lt_eval w zero wt
  have div : 0 < A.weight i / r ↔ 0 < A.weight i := by rw [lt_div_iff₀ (by positivity),zero_mul]
  by_cases pos : 0 < A.weight i
  · let e : Edge N := ⟨A.src i,A.dst i,A.weight i/r,div.mpr pos⟩
    obtain ⟨t,⟨b,c,run⟩,out,keep,mem⟩ := replicate_spec ptr rows (e := e) ⟨src,dst,wt⟩ count cap fit
    rw [copies,dite_eq_left pos]
    exact ⟨_,⟨b+1,by omega,.branch_pos (cmp.trans (by simp [div,pos])) run⟩,out,keep,mem⟩
  rw [copies,dite_eq_right pos,List.append_nil]
  exact ⟨s,⟨2,by omega,.branch_neg (cmp.trans (by simp [div,pos])) .skip⟩,rows,
    fun _ _ => rfl,fun _ _ => rfl⟩

end
end GraphAlgorithms.Elim.Incidence.Machine

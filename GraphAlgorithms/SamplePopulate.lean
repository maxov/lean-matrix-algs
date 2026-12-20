import GraphAlgorithms.SampleGround

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {w n m r N B p : ℕ} {s t : D} {H : Bag N} {e : Edge N}
  {G : Graph n m} {d : Vec n}

open GraphAlgorithms.Schur

def populate : Block :=
  .seq (.op (.const 3 (.word 0))) <|
  .loop (belowLength 3 2) (.seq stage (.seq place (.op (.alu .wordAdd 3 ![3,1]))))

theorem populate_spec (h : GroundData G d r B p s) (hd : ∀ i, 0 ≤ d i) (hr : 0 < r)
    (empty : Rows B p ([] : Bag (n+1)) s) (cap : (m+n)*r ≤ B) (fit : stop p (n+1) B < 2^w) :
    ∃ t, ExecWithin w populate s t (3+(m+n)*(17+27*r)) ∧
      Rows B p (Elim.split (grounded G d hd) r hr) t ∧
      (∀ j, Retain j → t.regs j = s.regs j) ∧ Outside s t p (stop p (n+1) B-p) := by
  let A := grounded G d hd
  let L := List.finRange (m+n)
  let hist (i : ℕ) := (L.take i).flatMap (copies A r hr)
  have size : m+n < 2^w := by
    have room := h.space
    unfold COO.width COO.height COO.weights COO.columns at room
    unfold stop values ids at fit
    omega
  let I (i : ℕ) (t : D) := t.regs 3 = .inl i ∧ Rows B p (hist i) t ∧
    (hist i).length ≤ i*r ∧ (∀ j, Retain j → t.regs j = s.regs j) ∧
    Outside s t p (stop p (n+1) B-p)
  have init : I 0 (s.set 3 (.inl 0)) := by
    refine ⟨rfl,?_,by simp [hist],fun j hj => Function.update_of_ne hj.1 _ _,fun _ _ => rfl⟩
    simp only [hist,List.take_zero,List.flatMap_nil]
    exact fun j => ⟨(empty j).len,(empty j).cells⟩
  let body : Block := .seq stage (.seq place (.op (.alu .wordAdd 3 ![3,1])))
  have step (i u) (z : I i u) (hi : i < m+n) :
      ∃ t, ExecWithin w body u t (10+(4+27*r+1)) ∧ I (i+1) t := by
    obtain ⟨idx,rows,sz,keep,mem⟩ := z
    have hu := h.keep keep mem h.space
    let j : Fin (m+n) := ⟨i,hi⟩
    obtain ⟨y,load,a,b,c⟩ := stage_spec hu hd hr j idx fit
    have f := Frame.scratch load {j | 8 ≤ j.val ∧ j.val ≤ 11} (by decide)
    have same (k : Reg) (hk : Retain k) : y.regs k = u.regs k :=
      f.reg k ((show ∀ k : Reg, Retain k → k ∉ {j : Reg | 8 ≤ j.val ∧ j.val ≤ 11} by decide) k hk)
    have hy := hu.keep same (z := 0) (fun _ _ => congrFun f.mem_eq _) hu.space
    have room := Nat.mul_le_mul_right r hi
    rw [Nat.succ_mul] at room
    have old := rows.keep (t := y) (by omega) (fun _ _ _ => congrFun f.mem_eq _)
    obtain ⟨t,put,out,kt,mt⟩ := place_spec (A := A) j hr hy.toPointers old a b c hy.zero
      hy.copies (by omega) fit
    have inc := exec_wordAdd (dst := 3) ((kt 3 (by decide)).trans ((f.reg 3 (by decide)).trans idx))
      ((kt 1 (by decide)).trans hy.one) (by omega : i+1 < 2^w)
    have eq : hist (i+1) = hist i ++ copies A r hr j := by
      have lt : i < L.length := by simpa [L]
      have e : L[i] = j := Fin.ext (by simp [L,j])
      simp [hist,List.take_succ_eq_append_getElem lt,e]
    refine ⟨_,load.seq (put.seq inc.within),rfl,?_,?_,?_,
      fun k hk => (mt k hk).trans ((congrFun f.mem_eq _).trans (mem k hk))⟩
    · rw [eq]
      exact fun k => ⟨(out k).len,(out k).cells⟩
    · rw [eq,List.length_append,Nat.succ_mul]
      apply Nat.add_le_add sz
      unfold copies
      split <;> simp
    intro k hk
    have rest : Rest k := (show ∀ k : Reg, Retain k → Rest k by decide) k hk
    exact (Function.update_of_ne hk.1 _ _).trans ((kt k rest).trans ((same k hk).trans (keep k hk)))
  obtain ⟨t,run,_,out,_,keep,mem⟩ := scan 3 2 size I
    (fun _ _ z => ⟨z.1,(z.2.2.2.1 2 (by decide)).trans h.len⟩) init step
  have full : hist (m+n) = Elim.split A r hr := by
    unfold hist
    rw [List.take_of_length_le (by simp [L])]
    rfl
  rw [full] at out
  rw [show 3+(m+n)*(17+27*r) = 1+((m+n)*(10+(4+27*r+1)+2)+2) by ring]
  exact ⟨_,(exec_word (Nat.two_pow_pos w)).within.seq run,out,keep,mem⟩

end
end GraphAlgorithms.Elim.Incidence.Machine

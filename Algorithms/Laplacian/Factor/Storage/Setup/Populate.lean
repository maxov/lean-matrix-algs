import Algorithms.Laplacian.Factor.Storage.Setup.Ground

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {w n m r N B p : ℕ} {s t : D} {H : Bag N} {e : Edge N}
  {G : Graph n m} {d : Vec n}

open GraphAlgorithms.Schur

def populateFrom (readEdge : Block) : Block :=
  .seq (.op (.const 3 (.word 0))) <|
  .loop (belowLength 3 2) (.seq readEdge (.seq place (.op (.alu .wordAdd 3 ![3,1]))))

theorem populateFrom_spec {A : Graph N m} {readEdge : Block} {b : ℕ}
    (h : Pointers N B p s) (len : s.regs 2 = .inl m) (zero : s.regs 18 = .inr 0)
    (copiesCount : s.regs 16 = .inl r) (hr : 0 < r)
    (empty : Rows B p ([] : Bag N) s) (cap : m*r ≤ B) (fit : stop p N B < 2^w) (size : m < 2^w)
    (scratch : readEdge.ops.all fun o =>
      (Frame.destination o).any fun j => decide (8 ≤ j.val ∧ j.val ≤ 11))
    (get : ∀ i : Fin m, ∀ u : D, u.regs 3 = .inl i.val →
      (∀ j, Retain j → u.regs j = s.regs j) → Outside s u p (stop p N B-p) →
      ∃ y, ExecWithin w readEdge u y b ∧ y.regs 8 = .inl (A.src i).val ∧
        y.regs 9 = .inl (A.dst i).val ∧ y.regs 10 = .inr (A.weight i / r)) :
    ∃ t, ExecWithin w (populateFrom readEdge) s t (3+m*(b+7+27*r)) ∧
      Rows B p (Elim.split A r hr) t ∧
      (∀ j, Retain j → t.regs j = s.regs j) ∧ Outside s t p (stop p N B-p) := by
  let L := List.finRange m
  let hist (i : ℕ) := (L.take i).flatMap (copies A r hr)
  let I (i : ℕ) (t : D) := t.regs 3 = .inl i ∧ Rows B p (hist i) t ∧
    (hist i).length ≤ i*r ∧ (∀ j, Retain j → t.regs j = s.regs j) ∧
    Outside s t p (stop p N B-p)
  have init : I 0 (s.set 3 (.inl 0)) := by
    refine ⟨rfl,?_,by simp [hist],fun j hj => Function.update_of_ne hj.1 _ _,fun _ _ => rfl⟩
    simp only [hist,List.take_zero,List.flatMap_nil]
    exact fun j => ⟨(empty j).len,(empty j).cells⟩
  let body : Block := .seq readEdge (.seq place (.op (.alu .wordAdd 3 ![3,1])))
  have step (i u) (z : I i u) (hi : i < m) :
      ∃ t, ExecWithin w body u t (b+(4+27*r+1)) ∧ I (i+1) t := by
    obtain ⟨idx,rows,sz,keep,mem⟩ := z
    let j : Fin m := ⟨i,hi⟩
    obtain ⟨y,load,a,col,c⟩ := get j u idx keep mem
    have f := Frame.scratch load {j | 8 ≤ j.val ∧ j.val ≤ 11} scratch
    have same (k : Reg) (hk : Retain k) : y.regs k = u.regs k :=
      f.reg k ((show ∀ k : Reg, Retain k → k ∉ {j : Reg | 8 ≤ j.val ∧ j.val ≤ 11} by decide) k hk)
    have regs (j : Reg) (hj : Retain j) : y.regs j = s.regs j := (same j hj).trans (keep j hj)
    have hy : Pointers N B p y := by
      obtain ⟨one,lens,lab,wt,dim⟩ := h
      constructor <;> rwa [regs _ (by decide)]
    have room := Nat.mul_le_mul_right r hi
    rw [Nat.succ_mul] at room
    have old := rows.keep (t := y) (by omega) (fun _ _ _ => congrFun f.mem_eq _)
    obtain ⟨t,put,out,kt,mt⟩ := place_spec (A := A) j hr hy old a col c
      ((regs _ (by decide)).trans zero) ((regs _ (by decide)).trans copiesCount) (by omega) fit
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
    (fun _ _ z => ⟨z.1,(z.2.2.2.1 2 (by decide)).trans len⟩) init step
  have full : hist m = Elim.split A r hr := by
    unfold hist
    rw [List.take_of_length_le (by simp [L])]
    rfl
  rw [full] at out
  rw [show 3+m*(b+7+27*r) = 1+(m*(b+(4+27*r+1)+2)+2) by ring]
  exact ⟨_,(exec_word (Nat.two_pow_pos w)).within.seq run,out,keep,mem⟩

def populate : Block := populateFrom stage

theorem populate_spec (h : GroundData G d r B p s) (hd : ∀ i, 0 ≤ d i) (hr : 0 < r)
    (empty : Rows B p ([] : Bag (n+1)) s) (cap : (m+n)*r ≤ B) (fit : stop p (n+1) B < 2^w) :
    ∃ t, ExecWithin w populate s t (3+(m+n)*(17+27*r)) ∧
      Rows B p (Elim.split (grounded G d hd) r hr) t ∧
      (∀ j, Retain j → t.regs j = s.regs j) ∧ Outside s t p (stop p (n+1) B-p) := by
  have size : m+n < 2^w := by
    have room := h.space
    unfold COO.width COO.height COO.weights COO.columns at room
    unfold stop values ids at fit
    omega
  exact populateFrom_spec (readEdge := stage) (b := 10) h.toPointers h.len h.zero
    h.copies hr empty cap fit size (by decide)
    (fun i _ cur keep mem => stage_spec (h.keep keep mem h.space) hd hr i cur fit)

end
end GraphAlgorithms.Elim.Incidence.Machine

import Algorithms.Laplacian.Schur.Coalesce.Emit

namespace GraphAlgorithms.Coalesce
open MatrixAlgorithms MatrixAlgorithms.Kernel GraphAlgorithms.Elim
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {w n m r c v p q : ℕ} {s t : D} {G : Graph n m}

variable {l : Bag n} {a : Vec (n*n)}

def select : Block :=
  .branch (belowLength 9 11) (.branch (.test .lt ![19,8]) push .skip) .skip

theorem select_spec (h : Slots n q s) (old : Stored q l s) (i : Fin (n*n))
    (left : s.regs 9 = .inl i.divNat.val) (right : s.regs 11 = .inl i.modNat.val)
    (wt : s.regs 8 = .inr (a i)) (cap : l.length < n*n) (wide : n < 2^w)
    (fit : limit q (n*n) < 2^w) :
    ∃ t, ExecWithin w select s t 9 ∧ Stored q (l++emit a i) t ∧ t.regs 3 = s.regs 3 ∧
      (∀ j, Saved j → t.regs j = s.regs j) ∧ (∀ j, j < q → t.mem j = s.mem j) := by
  have cmp := wordLt_eval (i.divNat.isLt.trans wide) (i.modNat.isLt.trans wide) left right
  change _ = some (decide (i.divNat < i.modNat)) at cmp
  by_cases less : i.divNat < i.modNat
  · rw [decide_eq_true less] at cmp
    have test := lt_eval w h.zero wt
    by_cases pos : 0 < a i
    · rw [emit,dite_eq_left ⟨less,pos⟩]
      obtain ⟨t,run,out,cur,regs,mem⟩ := push_spec h old ⟨i.divNat,i.modNat,a i,pos⟩
        left right wt cap wide fit
      exact ⟨_,⟨9,le_rfl,.branch_pos cmp (.branch_pos (test.trans (by simp [pos])) run)⟩,
        out,cur,regs,mem⟩
    simp only [emit,pos,and_false,↓reduceDIte,List.append_nil]
    exact ⟨_,⟨3,by decide,.branch_pos cmp (.branch_neg (test.trans (by simp [pos])) .skip)⟩,
      old,rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  simp only [emit,less,false_and,↓reduceDIte,List.append_nil]
  exact ⟨_,⟨2,by decide,.branch_neg (cmp.trans (by simp [less])) .skip⟩,
    old,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

def read : Block :=
  .seq (.op (.alu .wordDiv 9 ![3,15])) <|
  .seq (.op (.alu .wordMod 11 ![3,15])) (loadAt 8 10 4 3)

def step : Block := .seq read (.seq select (.op (.alu .wordAdd 3 ![3,1])))

theorem step_spec (h : Slots n q s) (old : Stored q l s) (i : Fin (n*n))
    (cur : s.regs 3 = .inl i.val) (data : Holds s (q-n*n) a)
    (cap : l.length ≤ i.val) (wide : n < 2^w) (space : n*n ≤ q)
    (fit : limit q (n*n) < 2^w) :
    ∃ t, ExecWithin w step s t (4+(9+1)) ∧ Stored q (l++emit a i) t ∧
      t.regs 3 = .inl (i.val+1) ∧ Slots n q t ∧ (∀ j, j < q → t.mem j = s.mem j) := by
  have high : q < 2^w := by unfold limit vals cols at fit; omega
  have pos : 0 < n := Nat.pos_of_mul_pos_left (Nat.zero_lt_of_lt i.isLt)
  have got : ∃ t, Exec w read s t 4 ∧ t.regs 9 = .inl i.divNat.val ∧
      t.regs 11 = .inl i.modNat.val ∧ t.regs 8 = .inr (a i) := by
    exact ⟨_,thenDo 3 (exec_wordDiv cur h.dim (by omega) wide pos) <|
      thenDo 2 (exec_wordMod (i := i.val) (j := n) (by exact cur) (by exact h.dim)
        (by omega) wide pos)
        (exec_loadFieldAt (a := q-n*n) (i := i.val) (by exact h.start) (by exact cur)
          (by omega) (data i)),rfl,rfl,rfl⟩
  obtain ⟨d,run,left,right,wt⟩ := got
  have f := Frame.scratch run.within {8,9,10,11} (by decide)
  have hd := h.keep (t := d) (fun j hj => f.reg j (by
    exact (show ∀ j : Reg, Saved j → j ∉ ({8,9,10,11} : Set Reg) by decide) _ hj))
  obtain ⟨t,more,out,idx,k,mem⟩ := select_spec hd (old.keep (f.reg 16 (by decide)) f.mem_eq) i
    left right wt (cap.trans_lt i.isLt) wide fit
  have ht := hd.keep k
  have inc := exec_wordAdd (dst := 3) (idx.trans ((f.reg 3 (by decide)).trans cur))
    ht.one (by omega : i.val+1 < 2^w)
  exact ⟨_,run.within.seq (more.seq inc.within),out.keep rfl rfl,rfl,
    ht.keep (fun j hj => Function.update_of_ne (protected_ne hj.1).1 _ _),
    fun j hj => (mem j hj).trans (congrFun f.mem_eq j)⟩

end
end GraphAlgorithms.Coalesce

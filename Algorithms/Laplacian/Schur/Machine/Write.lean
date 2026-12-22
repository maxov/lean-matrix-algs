import Algorithms.Laplacian.Schur.Machine.Edits

namespace GraphAlgorithms.Schur.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n w p q r c v : ℕ} {s t : D} {A : Mat n} {k i : Fin n} {l : List (Edit n)}

def negative : Block :=
  .seq (.op (.alu .wordMul 9 ![14,3])) <| .seq (.op (.alu .wordAdd 9 ![17,9])) <|
  .seq (loadAt 9 10 6 9) (.op (.alu .neg 8 ![9]))

def quotient : Block := .seq negative (checkedDiv 8 21 11)

theorem quotient_spec (ptr : Row n p s) (idx : s.regs 17 = .inl k.val)
    (pivot : s.regs 21 = .inr (A k k)) (cur : s.regs 3 = .inl i.val)
    (data : Holds s p (Dense.flat A)) (room : finish p n < 2^w) :
    ∃ t, Exec w quotient s t 9 ∧ t.regs 9 = .inr (A i k) ∧
      t.regs 8 = .inr (mult A k i) ∧ t.regs 3 = .inl i.val ∧ Keep s t ∧ t.mem = s.mem := by
  have off := Dense.offset_lt i k
  unfold finish column tmp at room
  have read : ∃ d, Exec w negative s d 5 ∧ d.regs 9 = .inr (A i k) ∧
      d.regs 8 = .inr (-A i k) ∧ d.regs 3 = .inl i.val ∧ Keep s d ∧ d.mem = s.mem := by
    unfold negative
    refine ⟨_,thenDo 4 (exec_wordMul ptr.dim cur (by omega) (by omega) (by omega)) <|
      thenDo 3 (exec_wordAdd (u := k.val) (v := n*i.val) (by exact idx) rfl (by omega)) <|
      thenDo 1 (exec_loadFieldAt (a := p) (i := k.val+n*i.val) (by exact ptr.src) rfl (by omega)
        (Dense.cell data i k)) (exec_neg (x := A i k) rfl),rfl,rfl,cur,?_,rfl⟩
    intro j hj
    obtain ⟨_,b,c,f,_⟩ := protected_ne hj
    simp [Data.set,b,c,f]
  obtain ⟨d,run,x,y,cur',keep,mem⟩ := read
  obtain ⟨t,div,val,_,frame⟩ := checkedDiv_spec w y ((keep 21 (by decide)).trans pivot)
    (flag := 11) (by decide) (by decide)
  refine ⟨t,run.seq div,(frame.reg 9 (by decide)).trans x,val,(frame.reg 3 (by decide)).trans cur',
    ?_,frame.mem_eq.trans mem⟩
  intro j hj
  obtain ⟨_,a,_,_,b⟩ := protected_ne hj
  exact (frame.reg j (by simp [a,b])).trans (keep j hj)

def recordStep : Block := .seq quotient <| .seq (storeAt 8 10 18 3) <|
  .seq (.op (.const 10 (.rational 0))) <| .seq emit (.op (.alu .wordAdd 3 ![3,1]))

def editPrefix (l : List (Edit n)) (A : Mat n) (k : Fin n) (j : ℕ) :=
  l ++ ((List.finRange n).take j).filterMap (record A k)

structure Progress (s : D) (p : ℕ) (l : List (Edit n)) (A : Mat n) (k : Fin n) (j : ℕ)
    (t : D) : Prop where
  cur : t.regs 3 = .inl j
  table : Table p (editPrefix l A k j) t
  save : ∀ a, Protected a → a ≠ 16 → t.regs a = s.regs a
  col : ∀ a : Fin n, a.val < j → t.mem (column p n+a.val) = .inr (mult A k a)
  frame : ∀ a, a < column p n ∨ limit p n ≤ a → t.mem a = s.mem a

theorem recordStep_spec (net : Network A) (ptr : Slots n p s) (idx : s.regs 17 = .inl k.val)
    (pivot : s.regs 21 = .inr (A k k)) (data : Holds s p (Dense.flat A))
    (cap : l.length+n ≤ n*n) (room : limit p n < 2^w)
    (h : Progress s p l A k i.val t) :
    ∃ u, ExecWithin w recordStep t u 21 ∧ Progress s p l A k (i.val+1) u := by
  have r : rows p n = column p n+n+1 := rfl
  have bound : rows p n < limit p n := by unfold limit vals cols; omega
  have low : column p n = p+n*n+n*n := rfl
  have live : Slots n p t := ptr.keep fun j hj _ _ ne _ _ => h.save j hj ne
  have k' := (h.save 17 (by decide) (by decide)).trans idx
  obtain ⟨d,run,x,y,cur,keep,mem⟩ := quotient_spec live.toRow k'
    ((h.save 21 (by decide) (by decide)).trans pivot) h.cur
    (A := A) (fun j => (h.frame _ (by omega)).trans (data j)) (by unfold finish; omega : finish p n < 2^w)
  have store := exec_storeFieldAt (tmp := 10) ((keep 18 (by decide)).trans live.vec) cur
    (by omega : column p n+i.val < 2^w) (by decide) y
  let a := column p n+i.val
  let e := (((d.set 10 (.inl a)).write a (.inr (mult A k i))).set 10 (.inr 0))
  have saved : Keep t e := by
    intro j hj
    have n10 := (protected_ne hj).2.2.2.1
    simp [e,Data.set,Data.write,n10,keep j hj]
  have table : Table p (editPrefix l A k i.val) e := by
    apply h.table.keep (saved 16 (by decide))
    intro j hj
    simp [e,Data.set,Data.write,show j ≠ a by unfold a; omega,mem]
  have len : (editPrefix l A k i.val).length < n*n := by
    have b := List.length_filterMap_le (record A k) ((List.finRange n).take i.val)
    simp only [editPrefix,List.length_append,List.length_take,List.length_finRange] at *
    omega
  have ek := (saved 17 (by decide)).trans k'
  obtain ⟨f,step,done,regs,frame⟩ := emit_spec net
    (live.keep fun j hj _ _ _ _ _ => saved j hj) table ek (i := i) cur x rfl y len room
  have inc := exec_wordAdd (dst := 3) (u := i.val) (v := 1)
    ((regs 3 (by decide) (by decide)).trans cur)
    ((regs 1 (by decide) (by decide)).trans ((saved 1 (by decide)).trans live.one))
    (by omega : i.val+1 < 2^w)
  have zero : Exec (M := real) w (.op (.const 10 (.rational 0))) ((d.set 10 (.inl a)).write a
      (.inr (mult A k i))) e 1 := exec_zero
  refine ⟨_,run.within.seq (store.within.seq (zero.within.seq (step.seq inc.within))),
    rfl,?_,?_,?_,?_⟩
  · have hl : i.val < (List.finRange n).length := by simp
    have eq : editPrefix l A k (i.val+1) = editPrefix l A k i.val ++ (record A k i).toList := by
      simp [editPrefix,List.take_succ_eq_append_getElem hl,List.filterMap_append,List.filterMap_cons,
        Option.toList, List.getElem_finRange]
      cases record A k i <;> simp
    rw [eq]
    exact done.keep rfl (fun _ _ => rfl)
  · intro j hj ne
    exact (Function.update_of_ne hj.1 _ _).trans ((regs j (protected_ne hj).2.2.2.1 ne).trans
      ((saved j hj).trans (h.save j hj ne)))
  · intro j hj
    change f.mem _ = _
    rw [frame _ (by omega)]
    by_cases eq : j = i
    · subst j; simp [e,a,Data.set,Data.write]
    have neq : j.val ≠ i.val := fun same => eq (Fin.ext same)
    simp [e,a,Data.set,Data.write,neq,mem,h.col j (by omega)]
  · intro j hj
    change f.mem _ = _
    rw [frame _ (by omega)]
    simp [e,Data.set,Data.write,show j ≠ a by unfold a; omega,mem,h.frame j hj]

def recordAll : Block := .seq (.op (.const 3 (.word 0))) (.loop (belowLength 3 14) recordStep)

theorem recordAll_spec (net : Network A) (ptr : Slots n p s) (idx : s.regs 17 = .inl k.val)
    (pivot : s.regs 21 = .inr (A k k)) (data : Holds s p (Dense.flat A))
    (table : Table p l s) (cap : l.length+n ≤ n*n) (room : limit p n < 2^w) :
    ∃ t, ExecWithin w recordAll s t (1+(n*23+2)) ∧ Table p (l++edits A k) t ∧
      (∀ j, Protected j → j ≠ 16 → t.regs j = s.regs j) ∧
      Holds t (column p n) (mult A k) ∧ (∀ a, a < column p n ∨ limit p n ≤ a → t.mem a = s.mem a) := by
  have start : Progress s p l A k 0 (s.set 3 (.inl 0)) :=
    ⟨rfl, by simpa [editPrefix] using table.keep (t := s.set 3 (.inl 0)) rfl (fun _ _ => rfl),
      fun j hj _ => Function.update_of_ne hj.1 _ _,fun _ h => by omega,fun _ _ => rfl⟩
  obtain ⟨t,loop,h⟩ := scan (body := recordStep) (b := 21) 3 14
    (by unfold limit at room; omega : n < 2^w) (Progress s p l A k)
    (fun _ _ g => ⟨g.cur,(g.save 14 (by decide) (by decide)).trans ptr.dim⟩) start
    (fun j _ g hj => recordStep_spec (i := ⟨j,hj⟩) net ptr idx pivot data cap room g)
  have init := exec_word (s := s) (dst := 3) (Nat.two_pow_pos w)
  refine ⟨_,init.within.seq loop,?_,h.save,fun i => h.col i i.isLt,h.frame⟩
  simpa only [editPrefix,edits,List.take_of_length_le (List.length_finRange (n := n)).le] using h.table

end
end GraphAlgorithms.Schur.Machine

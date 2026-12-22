import Algorithms.Matrix.RowMajor.RankOne
import Algorithms.Matrix.Elimination.PivotColumn

namespace MatrixAlgorithms.Elimination
open MatrixAlgorithms.Dense Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n w q p : ℕ} {s d t : D} {A X : Mat n n} {v : Vec n} {k : Fin n}

def delta : Block := .seq (.op (.const 8 (.rational 0))) <|
  .branch (.test .wordEq ![9,17]) (.op (.const 8 (.rational 1))) .skip

theorem delta_spec {i : Fin n} (fit : n < 2^w) (row : s.regs 9 = .inl i.val)
    (idx : s.regs 17 = .inl k.val) :
    ∃ d, Exec w delta s d 3 ∧ d.regs 8 = .inr ((1 : Mat n n) i k) ∧ Frame {8} ∅ s d := by
  let u := s.set 8 (.inr 0)
  have test : (Cond.test (M := real) .wordEq ![9,17]).eval w u = some (decide (i = k)) := by
    simp [Cond.eval,real,model,admissible,evalTest,Fin.forall_fin_two,u,Data.set,row,idx,
      i.isLt.trans fit,k.isLt.trans fit,Fin.val_inj]
  by_cases same : i = k
  · exact ⟨_,exec_zero.seq (.branch_pos (test.trans (by simp [same])) exec_one),
      by rw [Matrix.one_apply,ite_eq_left same]; rfl,(Frame.set ..).trans (Frame.set ..)⟩
  exact ⟨u,exec_zero.seq (.branch_neg (test.trans (by simp [same])) .skip),
    by simp [u,Data.set,Matrix.one_apply_ne same],Frame.set ..⟩

def coefficient : Block :=
  .seq (.op (.alu .wordDiv 9 ![3,14])) <| .seq delta <|
  .seq (loadAt 9 10 18 9) <| .seq (.op (.alu .sub 8 ![8,9])) (checkedDiv 8 21 11)

theorem coefficient_spec (sp : Space w n q p) (h : Args n q p s)
    (idx : s.regs 17 = .inl k.val) (pivot : s.regs 21 = .inr (v k))
    (data : Holds s (colBase p n) v) (l : Fin (n*n)) (cur : s.regs 3 = .inl l.val) :
    ∃ d, Exec w coefficient s d 11 ∧ d.regs 8 = .inr (factor v k l.divNat) ∧
      d.regs 3 = .inl l.val ∧ Keep s d ∧ d.mem = s.mem := by
  obtain ⟨fit,count,room,_⟩ := sp.fits
  let i := l.divNat
  have row := exec_wordDiv (dst := 9) cur h.dim (l.isLt.trans count) fit
    (Nat.zero_lt_of_lt k.isLt)
  obtain ⟨u,init,one,save⟩ := delta_spec (s := s.set 9 (.inl i.val)) (i := i) (k := k)
    fit rfl idx
  have read := exec_loadFieldAt (dst := 9) (tmp := 10) ((save.reg 18 (by decide)).trans h.col)
    ((save.reg 9 (by decide)).trans (show (s.set 9 (.inl i.val)).regs 9 = .inl i.val from rfl))
    (by omega : colBase p n+i.val < 2^w) ((congrFun save.mem_eq _).trans (data i))
  let y := (u.set 10 (.inl (colBase p n+i.val))).set 9 (.inr (v i))
  have sub := exec_sub (s := y) (dst := 8) (a := 8) (b := 9) (w := w)
    (x := (1 : Mat n n) i k) (y := v i) one rfl
  let z := y.set 8 (.inr ((1 : Mat n n) i k-v i))
  obtain ⟨d,div,value,_,frame⟩ := checkedDiv_spec (s := z) (a := 8) (b := 21) (flag := 11)
    (x := (1 : Mat n n) i k-v i) (y := v k) w rfl ((save.reg 21 (by decide)).trans pivot)
    (by decide) (by decide)
  refine ⟨_,row.seq (init.seq (read.seq (sub.seq div))),value,
    (frame.reg 3 (by decide)).trans ((save.reg 3 (by decide)).trans cur),?_,
    frame.mem_eq.trans save.mem_eq⟩
  intro r hr
  obtain ⟨_,a,b,c,f⟩ := protected_ne hr
  rw [frame.reg r (by simp [a,f])]
  simp [z,y,Data.set,a,b,c,save.reg r a]

def entryUpdate : Block := .seq coefficient addRow

theorem updateRows_spec (sp : Space w n q p) (h : Args n q p s)
    (idx : s.regs 17 = .inl k.val) (pivot : s.regs 21 = .inr (v k))
    (dest : s.regs 4 = .inl (temp p n))
    (data : Holds s p (flat X)) (col : Holds s (colBase p n) v) :
    ∃ t, Exec w (update entryUpdate) s t (1+(n*n*25+2)) ∧
      Writes w (update entryUpdate) s (temp p n) (n*n) ∧
      Holds t (temp p n) (flat (eliminate X v k)) ∧ Keep s t ∧ Outside s t (temp p n) (n*n) := by
  obtain ⟨_,count,_,room⟩ := sp.fits
  have eq : temp p n = colBase p n+n := rfl
  have ec : colBase p n = p+n*n := rfl
  apply update_spec (b := 20) h.toBounds dest count room.le rfl
  intro l d g
  have arg := h.keep (d := d) (fun r hr _ _ _ _ _ => g.keep r hr)
  obtain ⟨u,factorRun,coeff,cur,keep,mem⟩ := coefficient_spec sp arg
    ((g.keep 17 (by decide)).trans idx) ((g.keep 21 (by decide)).trans pivot)
    (v := v) (fun r => (g.rest _ (by omega)).trans (col r)) l g.idx
  have inv := (keep 6 (by decide)).trans arg.inv
  have dim := (keep 14 (by decide)).trans arg.dim
  have pivotIdx := (keep 17 (by decide)).trans ((g.keep 17 (by decide)).trans idx)
  have x : Holds u p (flat X) := fun r =>
    (congrFun mem _).trans ((g.rest _ (by omega)).trans (data r))
  obtain ⟨e,run,out,idx',saved,same⟩ := addRow_spec l cur dim inv pivotIdx coeff x
    (by omega : p+n*n < 2^w)
  exact ⟨_,factorRun.seq run,out,idx',keep.trans saved,same.trans mem⟩

end
end MatrixAlgorithms.Elimination

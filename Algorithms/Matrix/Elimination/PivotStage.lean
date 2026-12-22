import Algorithms.Matrix.Elimination.PivotUpdate

namespace MatrixAlgorithms.Elimination
open MatrixAlgorithms.Dense Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n w q p : ℕ} {s d t : D} {A X : Mat n n} {v : Vec n} {k : Fin n}

def stage : Block :=
  .seq (.op (.copy 4 18)) <| .seq (.op (.copy 13 18)) <|
  .seq (zeroScatter product) <| .seq (loadAt 21 10 18 17) <|
  .seq (.op (.alu .mul 7 ![7,21])) <| .seq (.op (.copy 4 19)) <|
  .seq (update entryUpdate) <| .seq (.op (.copy 4 6)) <|
  .seq (Kernel.copy 19) (.op (.alu .wordAdd 17 ![17,1]))

def stageTime (n : ℕ) := 48*(n*n)+4*n+21

structure PivotState (n q p i : ℕ) (z : ℝ) (s : D) : Prop extends Args n q p s where
  base : s.regs 4 = .inl p
  idx : s.regs 17 = .inl i
  prod : s.regs 7 = .inr z

theorem stage_spec {z : ℝ} (sp : Space w n q p) (h : PivotState n q p k.val z s)
    (input : Holds s q (flat A)) (data : Holds s p (flat X)) :
    ∃ t, Exec w stage s t (stageTime n) ∧
      PivotState n q p (k.val+1) (z * column A X k k) t ∧
      Holds t p (flat (eliminate X (column A X k) k)) ∧ Outside s t p (scratch n) := by
  obtain ⟨fit,count,room,enough⟩ := sp.fits
  have ec : colBase p n = p+n*n := rfl
  have et : temp p n = colBase p n+n := rfl
  have cv : colBase p n < 2^w := by omega
  have left := exec_copy (dst := 4) h.col cv
  have right := exec_copy (s := s.set 4 (.inl (colBase p n))) (a := 18) (dst := 13)
    h.col cv
  let u := (s.set 4 (.inl (colBase p n))).set 13 (.inl (colBase p n))
  have gu : Args n q p u := h.toArgs.keep (by
    intro i _ a b _ _ _
    simp [u,Data.set,a,b])
  obtain ⟨a,run,values,frame⟩ := column_spec sp gu (k := k) h.idx rfl rfl
    (A := A) (X := X) (fun i => input i) (fun i => data i)
  let v := column A X k
  have arg : Args n q p a := gu.keep (by
    intro i hi _ ne _ _ _
    obtain ⟨b,c,d,e,f⟩ := protected_ne hi
    exact frame.reg _ (by simp [b,c,d,e,f,ne]))
  have idx : a.regs 17 = .inl k.val := (frame.reg 17 (by decide)).trans h.idx
  have prod : a.regs 7 = .inr z := (frame.reg 7 (by decide)).trans h.prod
  have stored : Holds a p (flat X) := fun l =>
    (frame.mem _ (by simp only [Set.mem_Ico]; omega)).trans (data l)
  have load := exec_loadFieldAt (dst := 21) (tmp := 10) arg.col idx
    (by omega : colBase p n+k.val < 2^w) (values k)
  let b := (a.set 10 (.inl (colBase p n+k.val))).set 21 (.inr (v k))
  have mul := exec_mul (s := b) (a := 7) (b := 21) (dst := 7) (w := w)
    (x := z) (y := v k) prod rfl
  let c := b.set 7 (.inr (z*v k))
  have dst := exec_copy (s := c) (a := 19) (dst := 4) arg.next (by omega : temp p n < 2^w)
  let d := c.set 4 (.inl (temp p n))
  have gd : Args n q p d := arg.keep (by
    intro i hi a' _ _ b' c'
    have ne := (protected_ne hi).2.2.2.1
    simp [d,c,b,Data.set,a',b',c',ne])
  obtain ⟨e,update,_,ans,keep,rest⟩ := updateRows_spec sp gd (k := k) (X := X) (v := v)
    idx rfl rfl (fun i => stored i) (fun i => values i)
  have dest := exec_copy (dst := 4) ((keep 6 (by decide)).trans gd.inv) (by omega : p < 2^w)
  let f := e.set 4 (.inl p)
  have gf : Args n q p f := gd.keep (by
    intro i hi ne _ _ _ _
    exact (Function.update_of_ne ne _ _).trans (keep i hi))
  let result := flat (eliminate X v k)
  obtain ⟨g,copy,_,out,save,last⟩ := copy_spec (z := fun i => .inr (result i))
    gf.toBounds (p := p) rfl gf.next (by decide) count (by omega) enough.le (.inr (by omega))
    (fun i => ans i) (fun _ => rfl)
  have gg : Args n q p g := gf.keep (fun i hi _ _ _ _ _ => save i hi)
  have index : g.regs 17 = .inl k.val :=
    (save 17 (by decide)).trans ((keep 17 (by decide)).trans idx)
  have inc := exec_wordAdd (dst := 17) index gg.one (by omega : k.val+1 < 2^w)
  have time : stageTime n = 1+(1+((4*n+n*n*16+7)+(2+(1+(1+((1+(n*n*25+2))+
      (1+((1+(n*n*7+2))+1)))))))) := by unfold stageTime; omega
  rw [time]
  refine ⟨_,left.seq (right.seq (run.seq (load.seq (mul.seq (dst.seq
    (update.seq (dest.seq (copy.seq inc)))))))),
    ⟨gg.keep (fun _ _ _ _ ne _ _ => Function.update_of_ne ne _ _),
     (save 4 (by decide)).trans rfl,rfl,(save 7 (by decide)).trans ((keep 7 (by decide)).trans rfl)⟩,
    out,?_⟩
  intro l hl
  unfold scratch at hl
  exact (last _ (by omega)).trans ((rest _ (by omega)).trans
    (frame.mem l (by simp only [Set.mem_Ico]; omega)))

end
end MatrixAlgorithms.Elimination

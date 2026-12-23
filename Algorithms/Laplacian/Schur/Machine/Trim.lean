import Algorithms.Laplacian.Schur.Theory.Spokes
import Algorithms.Matrix.Elimination.PivotLoop
import Algorithms.Laplacian.Schur.Machine.Row
import Algorithms.Matrix.Indexed.Scatter
import Computation.Memory.Scratch

/-!
# Trimming dense networks on the algebraic RAM

The first pass clears the omitted off-diagonal entries. A scatter pass
subtracts each lost weight from the diagonal of its row. Both passes
read the unmodified aggregate matrix.
-/
noncomputable section
namespace GraphAlgorithms.Schur.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {n w p q : ℕ} {s t : D} {A : Mat n}

private def masked (a b x : ℝ) := if a < b then 0 else x

/-- Comparing matrix entries directly handles the diagonal and both
spokes, including zero entries. The strict tests retain ties in the
omitted set. -/
private theorem omission (net : Network A) (r i j : Fin n) :
    masked 0 (A i j) (masked ((Spokes.denominator n : ℝ) * A i j) (A j r)
      (masked ((Spokes.denominator n : ℝ) * A i j) (A i r) (A i j))) =
      -Spokes.omitted A r i j := by
  have pos : (0:ℝ) < Spokes.denominator n := by unfold Spokes.denominator; positivity
  by_cases eq : i = j
  · subst j
    rcases (net.diag i).eq_or_lt with e|e
    · simp [Spokes.omitted,masked,← e]
    simp [Spokes.omitted,masked,e]
  rcases (net.off i j eq).eq_or_lt with e|e
  · simp [Spokes.omitted,masked,e]
  have neg := mul_neg_of_pos_of_neg pos e
  by_cases first : i = r
  · subst i
    simp [Spokes.omitted,masked,neg.trans_le (net.diag r)]
  by_cases last : j = r
  · subst j
    simp [Spokes.omitted,masked,neg.trans_le (net.diag r)]
  simp only [Spokes.omitted,masked,eq,first,last,or_self,ite_false,e.not_gt,
    mul_neg,le_min_iff,neg_le_neg_iff]
  split_ifs <;> simp_all only [not_lt,neg_zero,neg_neg] <;> grind

private def clearIf (a b : Reg) : Block :=
  .branch (.test .lt ![a,b]) (.op (.const 8 (.rational 0))) .skip

private theorem clearIf_spec (w : ℕ) {a b : Reg} {u v x : ℝ} (left : s.regs a = .inr u)
    (right : s.regs b = .inr v) (value : s.regs 8 = .inr x) :
    ∃ t, Exec w (clearIf a b) s t 2 ∧ t.regs 8 = .inr (masked u v x) ∧
      (∀ j, j ≠ 8 → t.regs j = s.regs j) ∧ t.mem = s.mem := by
  have test := lt_eval w left right
  unfold clearIf masked
  by_cases h : u < v
  · exact ⟨_,.branch_pos (test.trans (by simp [h])) exec_zero,by simp [h,Data.set],
      fun j hj => Function.update_of_ne hj _ _,rfl⟩
  exact ⟨s,.branch_neg (test.trans (by simp [h])) .skip,by simpa [h] using value,fun _ _ => rfl,rfl⟩

private def spoke (left : Bool) : Block :=
  .seq (if left then .op (.alu .wordDiv 9 ![3,14]) else .op (.alu .wordMod 9 ![3,14])) <|
  .seq (.op (.alu .wordMul 9 ![14,9])) <| .seq (loadAt 9 10 6 9) (clearIf 11 9)

private theorem spoke_spec (left : Bool) (r : Fin n) (root : r.val = 0)
    (j : Fin (n*n)) (idx : s.regs 3 = .inl j.val) (dim : s.regs 14 = .inl n)
    (src : s.regs 6 = .inl p) (mat : Holds s p (Dense.flat A))
    (room : p+n*n < 2^w) {x y : ℝ} (a : s.regs 11 = .inr x) (b : s.regs 8 = .inr y) :
    ∃ t, Exec w (spoke left) s t 6 ∧
      t.regs 8 = .inr (masked x (A (if left then j.divNat else j.modNat) r) y) ∧
      (∀ k, k ≠ 8 → k ≠ 9 → k ≠ 10 → t.regs k = s.regs k) := by
  let i := if left then j.divNat else j.modNat
  have off := Dense.offset_lt i r
  have cell := Dense.cell mat i r
  rw [root,zero_add] at off cell
  have hn := Nat.zero_lt_of_lt r.isLt
  have wide := (Nat.le_mul_self n).trans_lt (show n*n < 2^w from by omega)
  let d := (((s.set 9 (.inl i.val)).set 9 (.inl (n*i.val))).set 10
    (.inl (p+n*i.val))).set 9 (.inr (A i r))
  obtain ⟨t,check,out,_⟩ := clearIf_spec w (s := d) (a := 11) (b := 9) (v := A i r) a rfl b
  have run : Exec w (spoke left) s t 6 := by
    unfold spoke
    refine thenDo 5 (m := 1) (y := s.set 9 (.inl i.val)) ?_ <|
      thenDo 4 (exec_wordMul (i := n) (j := i.val) (by exact dim) rfl wide (by omega) (by omega)) <|
      thenDo 2 (exec_loadFieldAt (a := p) (i := n*i.val) (by exact src) rfl (by omega) cell) check
    cases left
    · exact exec_wordMod idx dim (by omega) wide hn
    · exact exec_wordDiv idx dim (by omega) wide hn
  refine ⟨t,run,out,fun k h₈ h₉ h₁₀ => ?_⟩
  exact (Frame.scratch run.within {8,9,10} (by cases left <;> decide)).reg k (by simp [h₈,h₉,h₁₀])

private def candidate : Block :=
  .seq (loadAt 8 10 6 3) <| .seq (.op (.alu .mul 11 ![12,8])) <|
  .seq (spoke true) <| .seq (spoke false) (clearIf 13 8)

private structure Test (p n : ℕ) (s : D) : Prop where
  dim : s.regs 14 = .inl n
  src : s.regs 6 = .inl p
  zero : s.regs 13 = .inr 0
  scale : s.regs 12 = .inr (Spokes.denominator n)

private theorem Test.keep (h : Test p n s) (k : Keep s t) : Test p n t :=
  ⟨(k _ (by decide)).trans h.dim,(k _ (by decide)).trans h.src,
    (k _ (by decide)).trans h.zero,(k _ (by decide)).trans h.scale⟩

private theorem masked_twice (b u v x : ℝ) :
    masked 0 (masked b v (masked b u x)) (masked b v (masked b u x)) =
      masked 0 x (masked b v (masked b u x)) := by
  unfold masked
  split_ifs <;> simp_all

private theorem candidate_spec (r : Fin n) (root : r.val = 0) (net : Network A)
    (j : Fin (n*n)) (idx : s.regs 3 = .inl j.val) (h : Test p n s)
    (mat : Holds s p (Dense.flat A)) (room : p+n*n < 2^w) :
    ∃ t, Exec w candidate s t 17 ∧
      t.regs 8 = .inr (-Spokes.omitted A r j.divNat j.modNat) := by
  let x := Dense.flat A j
  let b := (Spokes.denominator n : ℝ) * x
  let d := (((s.set 10 (.inl (p+j.val))).set 8 (.inr x)).set 11 (.inr b))
  obtain ⟨e,run,val,rest⟩ := spoke_spec true r root (s := d) j idx h.dim h.src
    mat room (x := b) (y := x) rfl rfl
  obtain ⟨f,go,val',keep⟩ := spoke_spec false r root j
    ((rest 3 (by decide) (by decide) (by decide)).trans idx)
    ((rest 14 (by decide) (by decide) (by decide)).trans h.dim)
    ((rest 6 (by decide) (by decide) (by decide)).trans h.src)
    (fun i => (congrFun (Frame.scratch run.within {8,9,10} (by decide)).mem_eq _).trans
      (mat i)) room (x := b) (rest 11 (by decide) (by decide) (by decide)) val
  obtain ⟨t,last,out,_⟩ := clearIf_spec w
    ((keep 13 (by decide) (by decide) (by decide)).trans
      ((rest 13 (by decide) (by decide) (by decide)).trans h.zero)) val' val'
  rw [masked_twice] at out
  refine ⟨_,?_,out.trans (congrArg Sum.inr (omission net r _ _))⟩
  unfold candidate
  exact thenDo 15 (exec_loadFieldAt h.src idx (by omega) (mat j)) <|
    thenDo 14 (exec_mul (x := (Spokes.denominator n : ℝ)) (y := x)
      (by exact h.scale) rfl) (run.seq (go.seq last))

private def fresh : Block :=
  .seq candidate <| .seq (loadAt 9 10 6 3) (.op (.alu .sub 8 ![9,8]))

private def debit : Block :=
  .seq candidate <| .seq (.op (.alu .wordDiv 9 ![3,14])) <|
  .seq (.op (.alu .wordMul 10 ![14,9])) (.op (.alu .wordAdd 9 ![9,10]))

private def delta (A : Mat n) (r : Fin n) : Vec (n*n) :=
  fun j => -Spokes.omitted A r j.divNat j.modNat

private def dest (j : Fin (n*n)) := finProdFinEquiv (j.divNat, j.divNat)

private theorem scatter_trim (A : Mat n) (r : Fin n) :
    scattered dest (delta A r) (Dense.flat A - delta A r) = Dense.flat (Spokes.trim A r) := by
  funext j
  obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective j
  unfold scattered
  rw [← finProdFinEquiv.sum_comp,Fintype.sum_prod_type,Pi.sub_apply,Dense.flat_apply,Dense.flat_apply]
  have fst (i j : Fin n) : (finProdFinEquiv (i,j)).divNat = i :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i,j))
  have snd (i j : Fin n) : (finProdFinEquiv (i,j)).modNat = j :=
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i,j))
  simp [dest,delta,Spokes.trim,fst,snd,ite_and]
  by_cases eq : a = b
  · subst b
    simp [sub_eq_add_neg]
  simp [eq,Ne.symm eq]

private theorem revise (r : Fin n) (root : r.val = 0) (net : Network A)
    (h : Test p n s) (args : Bounds s (n*n)) (out : s.regs 4 = .inl q)
    (data : Holds s p (Dense.flat A)) (sep : p+n*n ≤ q) (room : q+n*n < 2^w) :
    ∃ t, Exec w (update fresh) s t (1+(n*n*25+2)) ∧
      Holds t q (Dense.flat A - delta A r) ∧ Keep s t ∧ Outside s t q (n*n) := by
  have step : ∀ j : Fin (n*n), ∀ d, Prefix s q
      (fun i => .inr ((Dense.flat A - delta A r) i)) j.val d →
      ∃ e, Exec w fresh d e 20 ∧ e.regs 8 = .inr ((Dense.flat A - delta A r) j) ∧
        e.regs 3 = .inl j.val ∧ Keep d e ∧ e.mem = d.mem := by
    intro j d k
    have mat : Holds d p (Dense.flat A) := fun i => (k.rest _ (by omega)).trans (data i)
    have ptr := h.keep k.keep
    obtain ⟨e,run,y⟩ := candidate_spec r root net j k.idx ptr mat (by omega : p+n*n < 2^w)
    have f := Frame.scratch run.within {8,9,10,11} (by decide)
    have load := exec_loadFieldAt (dst := 9) (tmp := 10) ((f.reg 6 (by simp)).trans ptr.src) ((f.reg 3 (by simp)).trans k.idx)
      (by omega : p+j.val < 2^w) ((congrFun f.mem_eq _).trans (mat j))
    refine ⟨_,run.seq (load.seq (exec_sub (x := Dense.flat A j) (y := delta A r j) rfl
      (by exact y))),rfl,(f.reg 3 (by simp)).trans k.idx,?_,f.mem_eq⟩
    intro i hi
    obtain ⟨_,a,b,c,d'⟩ := protected_ne hi
    simp [Data.set,a,b,c,f.reg i (by simp [a,b,c,d'])]
  obtain ⟨t,run,_,held,keep,rest⟩ := update_spec args out (by omega) room.le rfl step
  exact ⟨t,run,held,keep,rest⟩

private theorem settle (r : Fin n) (root : r.val = 0) (net : Network A)
    (h : Test p n s) (args : Bounds s (n*n)) (out : s.regs 4 = .inl q)
    (data : Holds s p (Dense.flat A)) (sep : p+n*n ≤ q) (room : q+n*n < 2^w)
    (init : Holds s q (Dense.flat A - delta A r)) :
    ∃ t, Exec w (scatter debit) s t (1+(n*n*27+2)) ∧
      Holds t q (Dense.flat (Spokes.trim A r)) ∧ Keep s t ∧ Outside s t q (n*n) := by
  have step : ∀ j : Fin (n*n), ∀ d, Keep s d → Outside s d q (n*n) → d.regs 3 = .inl j.val →
      ∃ e, Exec w debit d e 20 ∧ e.regs 9 = .inl (dest j).val ∧ e.regs 8 = .inr (delta A r j) ∧
        e.regs 3 = .inl j.val ∧ Keep d e ∧ e.mem = d.mem := by
    intro j d keep rest idx
    have mat : Holds d p (Dense.flat A) := fun i => (rest _ (by omega)).trans (data i)
    have ptr := h.keep keep
    obtain ⟨e,run,y⟩ := candidate_spec r root net j idx ptr mat (by omega : p+n*n < 2^w)
    have f := Frame.scratch run.within {8,9,10,11} (by decide)
    have off := Dense.offset_lt j.divNat j.divNat
    have wide := (Nat.le_mul_self n).trans_lt (show n*n < 2^w from by omega)
    have k := (f.reg 3 (by simp)).trans idx
    have len := (f.reg 14 (by simp)).trans ptr.dim
    unfold debit
    refine ⟨_,run.seq (thenDo 2 (exec_wordDiv k len (by omega) wide (Nat.zero_lt_of_lt r.isLt)) <|
      thenDo 1 (exec_wordMul (i := n) (j := j.divNat.val) (by exact len) rfl wide
        (by omega) (by omega))
        (exec_wordAdd (u := j.divNat.val) (v := n*j.divNat.val) rfl rfl
          (by omega))),rfl,y,k,?_,f.mem_eq⟩
    intro i hi
    obtain ⟨_,a,b,c,d'⟩ := protected_ne hi
    simp [Data.set,b,c,f.reg i (by simp [a,b,c,d'])]
  obtain ⟨t,run,_,held,keep,rest⟩ := scatter_spec dest (delta A r) _ args out
    (by omega) room.le init rfl step
  rw [scatter_trim] at held
  exact ⟨t,run,held,keep,rest⟩

structure Base (n p : ℕ) (s : D) : Prop extends Bounds s (n*n) where
  src : s.regs 6 = .inl p
  dim : s.regs 14 = .inl n

private def configure : Block :=
  .seq (.op (.alu .wordAdd 4 ![6,2])) <| .seq (.op (.const 13 (.word 2))) <|
  .seq (.op (.alu .wordSub 12 ![14,13])) <|
  .seq (.branch (belowLength 12 1) (.op (.const 12 (.word 1))) .skip) <|
  .seq (.op (.alu .wordMul 12 ![13,12])) <| .seq (.op (.alu .toField 12 ![12]))
    (.op (.const 13 (.rational 0)))

private theorem configure_spec (h : Base n p s) (many : 2 ≤ n) (room : p+n*n < 2^w) :
    ∃ d, Exec w configure s d 8 ∧ Test p n d ∧ d.regs 4 = .inl (tmp p n) ∧
      Bounds d (n*n) ∧ d.mem = s.mem := by
  have wide := (Nat.le_mul_self n).trans_lt (show n*n < 2^w from by omega)
  have cap : Spokes.denominator n < 2^w := by
    have a := Nat.mul_le_mul many (show max 1 (n-2) ≤ n from by omega)
    exact a.trans_lt (by omega)
  let d := (((s.set 4 (.inl (p+n*n))).set 13 (.inl 2)).set 12 (.inl (n-2)))
  have cmp := wordLt_eval (s := d) (idx := 12) (len := 1)
    (by omega : n-2 < 2^w) (by omega : 1 < 2^w) rfl h.one
  have bump : ∃ e, Exec w (.branch (belowLength 12 1) (.op (.const 12 (.word 1))) .skip) d e 2 ∧
      e.regs 12 = .inl (max 1 (n-2)) ∧ e.regs 13 = .inl 2 := by
    by_cases z : n-2 < 1
    · rw [max_eq_left z.le]
      exact ⟨_,.branch_pos (cmp.trans (by simp [z])) (exec_word (by omega)),rfl,rfl⟩
    rw [max_eq_right (not_lt.mp z)]
    exact ⟨d,.branch_neg (cmp.trans (by simp [z])) .skip,rfl,rfl⟩
  obtain ⟨e,go,len,two⟩ := bump
  have run : ∃ t, Exec w configure s t 8 ∧ t.regs 12 = .inr (Spokes.denominator n) ∧
      t.regs 13 = .inr 0 ∧ t.regs 4 = .inl (tmp p n) := by
    unfold configure
    refine ⟨_,thenDo 7 (exec_wordAdd h.src h.len room) <| thenDo 6 (exec_word (by omega : 2 < 2^w)) <|
      thenDo 5 (exec_wordSub (i := n) (j := 2) (by exact h.dim) rfl wide many) <| thenDo 3 go <|
      thenDo 2 (exec_wordMul two len (by omega) (by omega) cap) <|
      thenDo 1 (exec_toField (i := Spokes.denominator n) rfl cap) exec_zero,rfl,rfl,Frame.saved go.within 4 (by decide)⟩
  obtain ⟨t,run,scale,zero,out⟩ := run
  have f := Frame.scratch run.within {4,12,13} (by decide)
  refine ⟨t,run,⟨(f.reg _ (by simp)).trans h.dim,(f.reg _ (by simp)).trans h.src,
    zero,scale⟩,out,⟨(f.reg _ (by simp)).trans h.one,(f.reg _ (by simp)).trans h.len⟩,f.mem_eq⟩

def trim : Block :=
  .seq configure <| .seq (update fresh) <| .seq (scatter debit) <|
  .seq (.op (.copy 5 4)) (.op (.alu .wordAdd 6 ![4,2]))

theorem trim_spec (net : Network A) (many : 2 ≤ n) (args : Base n p s)
    (data : Holds s p (Dense.flat A)) (room : column p n < 2^w) :
    ∃ t, Exec w trim s t (52*(n*n)+16) ∧
      Holds t (tmp p n) (Dense.flat (Spokes.trim A ⟨0,by omega⟩)) ∧
      Elimination.Input n (tmp p n) (column p n) t ∧ Outside s t (tmp p n) (n*n) ∧
      t.regs 0 = s.regs 0 ∧ t.regs 15 = s.regs 15 := by
  let r : Fin n := ⟨0,by omega⟩
  have off : p+n*n = tmp p n := rfl
  unfold column at room
  obtain ⟨d,init,h,base,bounds,mem⟩ := configure_spec args many (by omega : p+n*n < 2^w)
  have mat : Holds d p (Dense.flat A) := fun i => (congrFun mem _).trans (data i)
  obtain ⟨e,go,first,keep,rest⟩ := revise r rfl net h bounds base mat off.le room
  obtain ⟨u,finish,out,k,f⟩ := settle r rfl net (h.keep keep)
    ⟨(keep 1 (by decide)).trans bounds.one,(keep 2 (by decide)).trans bounds.len⟩
    ((keep 4 (by decide)).trans base)
    (fun i => (rest _ (by omega)).trans (mat i)) off.le room first
  have save := keep.trans k
  have last := (save 4 (by decide)).trans base
  have dim := (save 14 (by decide)).trans h.dim
  have one := (save 1 (by decide)).trans bounds.one
  have len := (save 2 (by decide)).trans bounds.len
  have copy := exec_copy (dst := 5) last (by omega : tmp p n < 2^w)
  have inc := exec_wordAdd (x := u.set 5 (.inl (tmp p n))) (dst := 6) (a := 4) (b := 2)
    (u := tmp p n) (v := n*n) last len room
  have run : Exec w trim s ((u.set 5 (.inl (tmp p n))).set 6 (.inl (column p n))) (52*(n*n)+16) := by
    unfold trim
    rw [show 52*(n*n)+16 = 8+((1+(n*n*25+2))+((1+(n*n*27+2))+(1+1))) by omega]
    exact init.seq (go.seq (finish.seq (copy.seq inc)))
  exact ⟨_,run,out,⟨⟨one,len⟩,rfl,rfl,dim⟩,
    fun j hj => (f j hj).trans ((rest j hj).trans (congrFun mem j)),
    Frame.saved run.within 0 (by decide),Frame.saved run.within 15 (by decide)⟩

end GraphAlgorithms.Schur.Machine

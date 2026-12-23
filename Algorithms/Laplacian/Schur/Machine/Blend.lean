import Algorithms.Laplacian.Schur.Machine.Stack
import Algorithms.Laplacian.Schur.Theory.Materialize
import Computation.Algebraic.Literal

/-!
# Merging a child correction with the eliminated coordinates

The first and third temporary vectors hold Cx and CSCx respectively,
where C represents the child preconditioner. All three temporaries
sit immediately after the n-cell vector being updated in place.
-/
noncomputable section
namespace GraphAlgorithms.Schur.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {n k w p r : ℕ} {s t : D} {i : Fin n} {A : Mat n}

abbrev tempEnd (r n k : ℕ) := r+n+k+k+k

private def combine : Block :=
  .seq (.op (.alu .wordAdd 9 ![4,18])) <| .seq (.op (.alu .wordAdd 11 ![9,12])) <|
  .seq (.op (.alu .wordAdd 11 ![11,12])) <| .seq (loadAt 8 10 9 3) <|
  .seq (.op (.alu .mul 8 ![7,8])) <| .seq (loadAt 9 10 11 3) <|
  .seq (.op (.alu .mul 9 ![13,9])) <| .seq (.op (.alu .neg 9 ![9])) (.op (.alu .add 8 ![8,9]))

private theorem combine_spec (j : Fin k) (base : s.regs 4 = .inl r)
    (dim : s.regs 18 = .inl n) (small : s.regs 12 = .inl k) (cur : s.regs 3 = .inl j.val)
    (a : s.regs 7 = .inr (Halving.alpha k)) (b : s.regs 13 = .inr (Halving.beta k))
    {y z : Vec k} (first : Holds s (r+n) y) (last : Holds s (r+n+k+k) z)
    (room : tempEnd r n k < 2^w) :
    ∃ t, Exec w combine s t 11 ∧
      t.regs 8 = .inr ((Halving.alpha k : ℝ)*y j-(Halving.beta k : ℝ)*z j) := by
  unfold tempEnd at room
  unfold combine
  rw [sub_eq_add_neg]
  refine ⟨_,thenDo 10 (exec_wordAdd base dim (by omega)) <|
    thenDo 9 (exec_wordAdd (u := r+n) (v := k) rfl (by exact small) (by omega)) <|
    thenDo 8 (exec_wordAdd (u := r+n+k) (v := k) rfl (by exact small) (by omega)) <|
    thenDo 6 (exec_loadFieldAt (a := r+n) (i := j.val) rfl (by exact cur) (by omega) (first j)) <|
    thenDo 5 (exec_mul (x := (Halving.alpha k : ℝ)) (y := y j) (by exact a) rfl) <|
    thenDo 3 (exec_loadFieldAt (a := r+n+k+k) (i := j.val) rfl (by exact cur) (by omega) (last j)) <|
    thenDo 2 (exec_mul (x := (Halving.beta k : ℝ)) (y := z j) (by exact b) rfl) <|
    thenDo 1 (exec_neg (x := (Halving.beta k : ℝ)*z j) rfl)
      (exec_add (x := (Halving.alpha k : ℝ)*y j) (y := -((Halving.beta k : ℝ)*z j)) rfl rfl),rfl⟩

private def atPivot : Block :=
  .seq (.op (.alu .wordMul 9 ![18,3])) <| .seq (.op (.alu .wordAdd 9 ![3,9])) <|
  .seq (loadAt 9 10 21 9) <| .seq (loadAt 8 10 4 3) (checkedDiv 8 9 11)

private theorem atPivot_spec (base : s.regs 4 = .inl r) (dim : s.regs 18 = .inl n)
    (cur : s.regs 3 = .inl i.val) (src : s.regs 21 = .inl p)
    {x : ℝ} (cell : s.mem (r+i.val) = .inr x) (data : Holds s p (Dense.flat A))
    (sep : p+n*n ≤ r) (room : r+n < 2^w) :
    ∃ t, Exec w atPivot s t 10 ∧ t.regs 8 = .inr (x / A i i) := by
  have off := Dense.offset_lt i i
  let d := (((((s.set 9 (.inl (n*i.val))).set 9 (.inl (i.val+n*i.val))).set 10
    (.inl (p+(i.val+n*i.val)))).set 9 (.inr (A i i))).set 10 (.inl (r+i.val))).set 8 (.inr x)
  obtain ⟨t,run,out,_⟩ := checkedDiv_spec w (s := d) (a := 8) (b := 9) (flag := 11)
    (x := x) (y := A i i) rfl rfl (by decide) (by decide)
  unfold atPivot
  exact ⟨_,thenDo 9 (exec_wordMul dim cur (by omega) (by omega) (by omega)) <|
    thenDo 8 (exec_wordAdd (u := i.val) (v := n*i.val) (by exact cur) rfl (by omega)) <|
    thenDo 6 (exec_loadFieldAt (a := p) (i := i.val+n*i.val) (by exact src) rfl (by omega)
      (Dense.cell data i i)) <|
    thenDo 4 (exec_loadFieldAt (a := r) (i := i.val) (by exact base) (by exact cur) (by omega)
      cell) run,out⟩

private def mergeEntry : Block := .branch (belowLength 3 12) combine atPivot

private theorem merge_spec (args : Bounds s n) (base : s.regs 4 = .inl r)
    (dim : s.regs 18 = .inl n) (small : s.regs 12 = .inl (n/2)) (src : s.regs 21 = .inl p)
    (a : s.regs 7 = .inr (Halving.alpha (n/2))) (b : s.regs 13 = .inr (Halving.beta (n/2)))
    {x : Vec n} {y z : Vec (n/2)} (pre : Holds s r x)
    (first : Holds s (r+n) y) (last : Holds s (r+n+n/2+n/2) z)
    (data : Holds s p (Dense.flat (build A (Halving.order n)).mat))
    (sep : p+n*n ≤ r) (room : tempEnd r n (n/2) < 2^w) :
    ∃ t, Exec w (update mergeEntry) s t (1+(n*17+2)) ∧
      Writes w (update mergeEntry) s r n ∧
      Holds t r (Partial.scatter A (Halving.order n) (Halving.keep n) x
        ((Halving.alpha (n/2) : ℝ) • y - (Halving.beta (n/2) : ℝ) • z)) ∧
      Keep s t ∧ Outside s t r n := by
  have fit : r+n < 2^w := by unfold tempEnd at room; omega
  apply update_spec (b := 12) args base (by omega) fit.le rfl
  intro i d h
  have offset := (h.keep 4 (by decide)).trans base
  have size := (h.keep 18 (by decide)).trans dim
  have len := (h.keep 12 (by decide)).trans small
  have cmp := wordLt_eval (by omega : i.val < 2^w) (by omega : n/2 < 2^w) h.idx len
  have run : ∃ e, Exec w mergeEntry d e 12 ∧
      e.regs 8 = .inr (Partial.scatter A (Halving.order n) (Halving.keep n) x
        ((Halving.alpha (n/2) : ℝ) • y - (Halving.beta (n/2) : ℝ) • z) i) := by
    unfold Partial.scatter mergeEntry
    by_cases hi : i.val < n/2
    · rw [dite_eq_right ((Halving.survives i).mpr hi)]
      let j : Fin (n/2) := ⟨i.val,hi⟩
      obtain ⟨e,run,out⟩ := combine_spec (y := y) (z := z) j offset size len h.idx
        ((h.keep 7 (by decide)).trans a) ((h.keep 13 (by decide)).trans b)
        (fun l => (h.rest _ (by omega)).trans (first l))
        (fun l => (h.rest _ (by omega)).trans (last l)) room
      exact ⟨e,.branch_pos (cmp.trans (by simp [hi])) run,out⟩
    have piv := not_not.mp (mt (Halving.survives i).mp hi)
    rw [dite_eq_left piv]
    obtain ⟨e,run,out⟩ := atPivot_spec (i := i) (A := (build A (Halving.order n)).mat)
      offset size h.idx ((h.keep 21 (by decide)).trans src)
      ((h.rest _ (by omega)).trans (pre i))
      (fun l => (h.rest _ (by omega)).trans (data l)) sep fit
    exact ⟨e,.branch_neg (cmp.trans (by simp [hi])) run,out⟩
  obtain ⟨e,run,out⟩ := run
  have f := Frame.scratch run.within {8,9,10,11} (by decide)
  refine ⟨e,run,out,(f.reg 3 (by simp)).trans h.idx,?_,f.mem_eq⟩
  intro j hj
  obtain ⟨_,h8,h9,h10,h11⟩ := protected_ne hj
  exact f.reg j (by simp [h8,h9,h10,h11])

private def constants (a b : ℚ) : Block :=
  .seq (.op (.const 7 (.rational a))) (.op (.const 13 (.rational b)))

private def configureBlend : Block :=
  .seq (.op (.copy 2 18)) <| .seq (.op (.copy 4 22))
    (.branch (belowLength 1 12) (constants (60/41) (18/41)) (constants 1 0))

private theorem configureBlend_spec (one : s.regs 1 = .inl 1) (dest : s.regs 22 = .inl r)
    (dim : s.regs 18 = .inl n) (small : s.regs 12 = .inl (n/2)) (fit : r+n < 2^w)
    (pos : 0 < n) :
    ∃ t, ExecWithin w configureBlend s t 6 ∧ Bounds t n ∧ t.regs 4 = .inl r ∧
      t.regs 7 = .inr (Halving.alpha (n/2)) ∧ t.regs 13 = .inr (Halving.beta (n/2)) ∧
      t.regs 12 = s.regs 12 ∧ t.regs 18 = s.regs 18 ∧ t.regs 21 = s.regs 21 ∧ t.mem = s.mem := by
  let d := (s.set 2 (.inl n)).set 4 (.inl r)
  have cmp := wordLt_eval (s := d) (idx := 1) (len := 12) (by omega : 1 < 2^w)
    (by omega : n/2 < 2^w) one small
  have start := exec_copy (dst := 2) dim (by omega : n < 2^w)
  have ready := exec_copy (s := s.set 2 (.inl n)) (dst := 4) (a := 22) (n := r) dest
    (by omega : r < 2^w)
  unfold configureBlend constants Halving.alpha Halving.beta
  by_cases hi : 1 < n/2
  · simp only [ite_eq_right (show ¬n/2 < 2 by omega)]
    exact ⟨_,(start.within.seq (ready.within.seq
      (.branch_pos (cmp.trans (by simp [hi])) ((exec_rational w _).seq (exec_rational w _)).within))).mono (by decide),⟨one,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  simp only [ite_eq_left (show n/2 < 2 by omega)]
  exact ⟨_,start.within.seq (ready.within.seq
    (.branch_neg (cmp.trans (by simp [hi])) ((exec_rational w _).seq (exec_rational w _)).within)),⟨one,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def blend : Block := .seq configureBlend (update mergeEntry)

theorem blend_spec (one : s.regs 1 = .inl 1) (dest : s.regs 22 = .inl r)
    (dim : s.regs 18 = .inl n) (small : s.regs 12 = .inl (n/2)) (src : s.regs 21 = .inl p)
    {x : Vec n} {y z : Vec (n/2)} (pre : Holds s r x)
    (first : Holds s (r+n) y) (last : Holds s (r+n+n/2+n/2) z)
    (data : Holds s p (Dense.flat (build A (Halving.order n)).mat))
    (sep : p+n*n ≤ r) (room : tempEnd r n (n/2) < 2^w) (pos : 0 < n) :
    ∃ t, ExecWithin w blend s t (6+(1+(n*17+2))) ∧
      Holds t r (Partial.scatter A (Halving.order n) (Halving.keep n) x
        ((Halving.alpha (n/2) : ℝ) • y - (Halving.beta (n/2) : ℝ) • z)) ∧
      Outside s t r n := by
  obtain ⟨d,init,args,base,a,b,k,dn,ptr,mem⟩ := configureBlend_spec one dest dim small
    (by unfold tempEnd at room; omega : r+n < 2^w) pos
  obtain ⟨t,run,_,out,_,rest⟩ := merge_spec (A := A) (x := x) (y := y) (z := z) args base
    (dn.trans dim) (k.trans small) (ptr.trans src) a b
    (fun i => (congrFun mem _).trans (pre i)) (fun i => (congrFun mem _).trans (first i))
    (fun i => (congrFun mem _).trans (last i)) (fun i => (congrFun mem _).trans (data i)) sep room
  exact ⟨t,init.seq run.within,out,fun j hj => (rest j hj).trans (congrFun mem j)⟩

end GraphAlgorithms.Schur.Machine

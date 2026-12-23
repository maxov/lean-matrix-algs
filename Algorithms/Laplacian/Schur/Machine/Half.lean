import Computation.Record.Pop
import Algorithms.Laplacian.Schur.Machine.Run
import Algorithms.Laplacian.Schur.Theory.Halving

/-!
# Partial elimination on the algebraic RAM

The suffix loop begins at n/2, so the reduced matrix is the leading
principal block. Keep the full pivot table and the uncompressed edit
arrays for the return pass. Only the suffix length enters the time bound.
-/
noncomputable section
namespace GraphAlgorithms.Schur.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {n w p q : ℕ} {s : D} {A : Mat n}

private theorem order_eq (n : ℕ) : Halving.order n = (order n).drop (n/2) := by
  let pred := fun i : Fin n => decide (n/2 ≤ i.val)
  have below : ((order n).take (n/2)).filter pred = [] := by
    rw [List.filter_eq_nil_iff]
    intro a h
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
    rw [List.length_take] at hi
    simp [pred,order,List.getElem_take,List.getElem_finRange]
    omega
  have above : ((order n).drop (n/2)).filter pred = (order n).drop (n/2) := by
    rw [List.filter_eq_self]
    intro a h
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp h
    simp [pred,order,List.getElem_drop,List.getElem_finRange]
  change (order n).filter pred = _
  conv => lhs; rw [← List.take_append_drop (n/2) (order n)]
  rw [List.filter_append,below,above,List.nil_append]

def beginHalf : Block := .seq initializeFactor <| .seq (.op (.const 17 (.word 2)))
  (.op (.alu .wordDiv 17 ![14,17]))

theorem beginHalf_spec (args : Elimination.Input n p (tmp p n) s)
    (data : Holds s p (Dense.flat A)) (room : limit p n < 2^w) :
    ∃ t, Exec w beginHalf s t 13 ∧ Live p (build A []) t ∧
      t.regs 17 = .inl (n/2) ∧ t.regs 7 = .inl (finish p n) ∧ t.mem = s.mem := by
  obtain ⟨d,init,h,_,out,same⟩ := initializeFactor_spec args data room
  have cap := room
  unfold limit vals cols rows at cap
  have two := exec_word (s := d) (dst := 17) (by omega : 2 < 2^w)
  have read := exec_wordDiv (s := d.set 17 (.inl 2)) (a := 14) (b := 17)
    (i := n) (j := 2) (dst := 17) h.ptr.dim rfl (by omega : n < 2^w) (by omega) (by decide)
  refine ⟨_,init.seq (two.seq read),⟨?_,h.mat,h.table.keep rfl (fun _ _ => rfl)⟩,rfl,out,same⟩
  exact h.ptr.keep fun j _ _ ne _ _ _ => by simp [Data.set,ne]

def half : Block := .seq beginHalf stages

def halfTime (n : ℕ) := 13+((n-n/2)*(stageTime n+2)+2)

theorem half_spec (net : Network A) (args : Elimination.Input n p (tmp p n) s)
    (data : Holds s p (Dense.flat A)) (room : limit p n < 2^w) :
    ∃ t, ExecWithin w half s t (halfTime n) ∧
      Live p (build A (Halving.order n)) t ∧ t.regs 7 = .inl (finish p n) ∧
      t.regs 0 = s.regs 0 ∧ t.regs 15 = s.regs 15 ∧
      (∀ j, j < p ∨ limit p n ≤ j → t.mem j = s.mem j) := by
  obtain ⟨d,init,h,idx,out,same⟩ := beginHalf_spec args data room
  obtain ⟨t,go,live,z,b,frame⟩ := stages_from (Nat.div_le_self n 2) net h idx room
  rw [order_eq]
  refine ⟨t,init.within.seq go,live,?_,z.trans (Frame.saved init.within 0 (by decide)),
    b.trans (Frame.saved init.within 15 (by decide)),
    fun j hj => (frame j hj).trans (congrFun same j)⟩
  rw [Frame.saved go 7 (by decide)]
  exact out

/-- Use the surviving block as a row-major input to the smaller solver. -/
private def readCorner : Block :=
  .seq (.op (.alu .wordDiv 9 ![3,12])) <| .seq (.op (.alu .wordMul 9 ![14,9])) <|
  .seq (.op (.alu .wordMod 8 ![3,12])) <| .seq (.op (.alu .wordAdd 9 ![8,9]))
    (loadAt 8 10 6 9)

abbrev smaller (A : Mat n) := Partial.reduced A (Halving.order n) (Halving.keep n)

private theorem readCorner_spec (head : Bounds s (n/2*(n/2))) (src : s.regs 6 = .inl p)
    (dim : s.regs 14 = .inl n) (small : s.regs 12 = .inl (n/2))
    (out : s.regs 4 = .inl q)
    (data : Holds s p (Dense.flat (build A (Halving.order n)).mat))
    (sep : p+n*n ≤ q) (fit : n < 2^w) (room : q+n/2*(n/2) < 2^w) :
    ∃ t, Exec w (update readCorner) s t (1+(n/2*(n/2)*11+2)) ∧
      Writes w (update readCorner) s q (n/2*(n/2)) ∧
      Holds t q (Dense.flat (smaller A)) ∧ Keep s t ∧ Outside s t q (n/2*(n/2)) := by
  apply update_spec (b := 6) head out (by omega) room.le rfl
  intro a d h
  let i := a.divNat
  let j := a.modNat
  let x : Fin n := (Halving.keep n i).val
  let y : Fin n := (Halving.keep n j).val
  have off : j.val+n*i.val < n*n := Dense.offset_lt x y
  have cell := (h.rest _ (show p+(j.val+n*i.val) < q ∨ _ by omega)).trans
    (Dense.cell data x y)
  have len := (h.keep 12 (by decide)).trans small
  have ak := a.isLt.trans (by omega : n/2*(n/2) < 2^w)
  unfold readCorner
  refine ⟨_,thenDo 5 (exec_wordDiv h.idx len ak (by omega) (Nat.zero_lt_of_lt i.isLt)) <|
    thenDo 4 (exec_wordMul (i := n) (j := i.val) (by exact (h.keep _ (by decide)).trans dim)
      rfl fit (by omega) (by omega)) <|
    thenDo 3 (exec_wordMod (i := a.val) (j := n/2) (by exact h.idx) (by exact len)
      ak (by omega) (Nat.zero_lt_of_lt j.isLt)) <|
    thenDo 2 (exec_wordAdd (u := j.val) (v := n*i.val) rfl rfl (by omega))
    (exec_loadFieldAt (a := p) (i := j.val+n*i.val) (by exact (h.keep _ (by decide)).trans src)
      rfl (by omega) cell),rfl,h.idx,?_,rfl⟩
  intro l hl
  obtain ⟨_,h8,h9,h10,_⟩ := protected_ne hl
  simp [Data.set,h8,h9,h10]

/-- A parent stores the edit count, working matrix address and dimension
in the three cells immediately before its smaller matrix. -/
abbrev child (p n : ℕ) := limit p n + 3

def header (p n z : ℕ) : Cells := [.inl z,.inl p,.inl n]

private def reachHeader : Block :=
  .seq (.op (.alu .wordAdd 4 ![20,2])) <| .seq (.op (.alu .wordAdd 4 ![4,1])) <|
  .op (.alu .wordAdd 4 ![4,14])

private def resize : Block :=
  .seq (.op (.const 12 (.word 2))) <| .seq (.op (.alu .wordDiv 12 ![14,12])) <|
  .op (.alu .wordMul 2 ![12,12])

def descend : Block :=
  .seq reachHeader <| .seq (Record.emit 4 1 [16,6,14]) <| .seq resize (update readCorner)

def downTime (n : ℕ) := 12+(1+(n/2*(n/2)*11+2))

abbrev childEnd (p n : ℕ) := child p n+n/2*(n/2)

private theorem edits_fit (A : Mat n) :
    (build A (Halving.order n)).ops.length ≤ n*n := by
  have len : (Halving.order n).length ≤ n := by
    simpa [Halving.order] using
      List.length_filter_le (fun i : Fin n => decide (n/2 ≤ i.val)) (List.finRange n)
  exact (length_bound ..).trans (Nat.mul_le_mul_right n len)

theorem descend_spec (h : Live p (build A (Halving.order n)) s)
    (room : childEnd p n < 2^w) :
    ∃ t, Exec w descend s t (downTime n) ∧
      Record.Packed t (limit p n) (header p n (build A (Halving.order n)).ops.length) ∧
      Holds t (child p n) (Dense.flat (smaller A)) ∧ t.regs 4 = .inl (child p n) ∧
      t.regs 12 = .inl (n/2) ∧ Bounds t (n/2*(n/2)) ∧
      (∀ j, j < limit p n ∨ childEnd p n ≤ j → t.mem j = s.mem j) := by
  let z := (build A (Halving.order n)).ops.length
  have raw := edits_fit A
  have fit : child p n < 2^w := by unfold childEnd at room; omega
  have atEnd : vals p n+n*n+1+n = limit p n := rfl
  have cap : p+n*n ≤ limit p n := by unfold limit vals cols rows finish column tmp; omega
  have sz : n < 2^w := by unfold child limit at fit; omega
  have two : 2 < 2^w := by unfold child at fit; omega
  have len : z < 2^w := by unfold z; unfold child at fit; omega
  let d := ((s.set 4 (.inl (vals p n+n*n))).set 4 (.inl (vals p n+n*n+1))).set 4
    (.inl (limit p n))
  have start := exec_wordAdd (dst := 4) h.ptr.value h.ptr.len
    (by unfold child at fit; omega : vals p n+n*n < 2^w)
  have begin : Exec w reachHeader s d 3 := by
    unfold reachHeader
    refine start.seq ((exec_wordAdd (u := vals p n+n*n) (v := 1) rfl (by exact h.ptr.one) ?_).seq
      (exec_wordAdd (u := vals p n+n*n+1) (v := n) rfl (by exact h.ptr.dim) ?_))
    all_goals unfold child at fit; omega
  have valid : Record.Valid w (header p n z) := by
    simp [Record.Valid,header,admissible,len,sz,show p < 2^w by unfold child at fit; omega]
  obtain ⟨e,save,out,data,fr,mem⟩ := Record.emit_spec (s := d) [16,6,14]
    (ptr := 4) (one := 1) (p := limit p n) rfl h.ptr.one (by decide) (by decide) fit
    (vs := header p n z) (by simp [d,Data.set,h.ptr.dim,h.ptr.src,h.table.count,header,z]) valid
  let k := n/2
  let f := ((e.set 12 (.inl 2)).set 12 (.inl k)).set 2 (.inl (k*k))
  have move : Exec w resize e f 3 := by
    unfold resize
    refine (exec_word two).seq ((exec_wordDiv (i := n) (j := 2)
      (by exact (fr _ (by decide)).trans h.ptr.dim) rfl sz two (by decide)).seq
      (exec_wordMul (i := k) (j := k) rfl rfl (by omega) (by omega) ?_))
    unfold childEnd at room
    unfold k
    omega
  have before : p+n*n ≤ child p n := by unfold child; omega
  have held : Holds f p (Dense.flat (build A (Halving.order n)).mat) :=
    fun i => (mem _ (by omega)).trans (h.mat i)
  obtain ⟨t,run,_,mat,keep,frame⟩ := readCorner_spec (A := A) (s := f)
    ⟨(fr _ (by decide)).trans h.ptr.one,rfl⟩ ((fr _ (by decide)).trans h.ptr.src)
    ((fr _ (by decide)).trans h.ptr.dim) rfl out held before sz room
  refine ⟨t,?_,data.frame (fun j _ hj => frame j (by
      change j < limit p n+3 at hj
      exact .inl hj)),mat,(keep _ (by decide)).trans out,(keep _ (by decide)).trans rfl,
    ⟨(keep _ (by decide)).trans ((fr _ (by decide)).trans h.ptr.one),
      (keep _ (by decide)).trans rfl⟩,?_⟩
  · unfold descend downTime
    rw [show 12 = 3+(2*3+3) by decide, Nat.add_assoc 3, Nat.add_assoc (2*3)]
    exact begin.seq (save.seq (move.seq run))
  intro j hj
  unfold childEnd child at hj
  exact (frame _ (by simp only [List.length_cons,List.length_nil]; omega)).trans
    (mem _ (by simp only [List.length_cons,List.length_nil]; omega))

/-- The information a child must preserve for the reverse pass. The
length of each sparse array is recovered from the header at runtime. -/
structure Stored (p : ℕ) (A : Mat n) (s : D) : Prop where
  mat : Holds s p (Dense.flat (build A (Halving.order n)).mat)
  data : COO.Arrays s (rows p n) (cols p n) (vals p n)
    (entries (build A (Halving.order n)).ops)
  info : Record.Packed s (limit p n) (header p n (build A (Halving.order n)).ops.length)

private theorem protect {t : D}
    (mat : Holds s p (Dense.flat (build A (Halving.order n)).mat))
    (data : COO.Arrays s (rows p n) (cols p n) (vals p n)
      (entries (build A (Halving.order n)).ops))
    (info : Record.Packed t (limit p n) (header p n (build A (Halving.order n)).ops.length))
    (frame : ∀ j, j < limit p n → t.mem j = s.mem j) : Stored p A t := by
  have raw := edits_fit A
  have spec : p+n*n ≤ limit p n := by unfold limit vals cols rows finish column tmp; omega
  refine ⟨fun i => (frame _ (by omega)).trans (mat i),⟨?_,?_,?_⟩,info⟩
  · exact fun i => (frame _ (by unfold limit vals cols; omega)).trans (data.row i)
  · exact fun i => (frame _ (by unfold limit vals; omega)).trans (data.col i)
  · exact fun i => (frame _ (by unfold limit; omega)).trans (data.weight i)

theorem Stored.keep {t : D} (h : Stored p A s)
    (frame : ∀ j, j < child p n → t.mem j = s.mem j) : Stored p A t :=
  protect h.mat h.data (h.info.frame fun j _ hj => frame j hj)
    (fun j hj => frame j (by unfold child; omega))

def reduce : Block := .seq half descend

theorem reduce_spec (net : Network A) (args : Elimination.Input n p (tmp p n) s)
    (data : Holds s p (Dense.flat A)) (room : childEnd p n < 2^w) :
    ∃ t, ExecWithin w reduce s t (halfTime n+downTime n) ∧ Stored p A t ∧
      Holds t (child p n) (Dense.flat (smaller A)) ∧ t.regs 4 = .inl (child p n) ∧
      t.regs 12 = .inl (n/2) ∧ Bounds t (n/2*(n/2)) ∧
      t.regs 0 = s.regs 0 ∧ t.regs 15 = s.regs 15 ∧
      (∀ j, j < p ∨ childEnd p n ≤ j → t.mem j = s.mem j) := by
  have top : limit p n < childEnd p n := by unfold childEnd child; omega
  have base : p ≤ limit p n := by unfold limit vals cols rows finish column tmp; omega
  obtain ⟨d,run,h,_,z,b,frame⟩ := half_spec net args data (top.trans room)
  obtain ⟨t,step,info,mat,out,dim,head,rest⟩ := descend_spec h room
  refine ⟨_,run.seq step.within,protect h.mat h.table.data info (fun j hj => rest j (.inl hj)),
    mat,out,dim,head,(Frame.saved step.within 0 (by decide)).trans z,
    (Frame.saved step.within 15 (by decide)).trans b,
    fun j hj => (rest j (by omega)).trans (frame j (by omega))⟩

end GraphAlgorithms.Schur.Machine

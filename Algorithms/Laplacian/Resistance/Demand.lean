import Algorithms.Laplacian.Resistance.Prepare

/-!
# One signed right-hand side from a row of random bits

Each word in the row is read once and overwritten by its signed edge scale.
The two endpoint scatters use that row as their source, so the only new
storage is the output vertex vector. Neither the graph nor the coefficients
need to be copied between solves.
-/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m w p q a : ℕ} {G : Graph n m} {ε : ℝ} {s : D} {σ : Fin m → Bool}

/-- The word representation used by the fair-bit source. -/
def BitRow (s : D) (q : ℕ) (σ : Fin m → Bool) :=
  ∀ e, s.mem (q+e.val) = .inl (σ e).toNat

private def signCell : Block :=
  .seq (loadAt 9 10 16 3) <| .seq (loadAt 8 10 4 3) <|
  .seq (.op (.alu .toField 8 ![8])) <| .seq (.op (.alu .mul 8 ![9,8])) <|
  .seq (.op (.alu .add 8 ![8,8])) (.op (.alu .sub 8 ![8,9]))

private theorem signCell_spec {i : ℕ} {x : ℝ} {b : Bool} (base : s.regs 16 = .inl a)
    (row : s.regs 4 = .inl q) (idx : s.regs 3 = .inl i)
    (cell : s.mem (a+i) = .inr x) (bit : s.mem (q+i) = .inl b.toNat)
    (fit : a+i < 2^w) (room : q+i < 2^w) (wide : 1 < 2^w) :
    ∃ t, Exec w signCell s t 8 ∧ t.regs 8 = .inr (x * SC.sg b) ∧ t.regs 3 = .inl i ∧
      Keep s t ∧ t.mem = s.mem := by
  have load := exec_loadFieldAt (dst := 9) (tmp := 10) base idx fit cell
  let d := (s.set 10 (.inl (a+i))).set 9 (.inr x)
  have valid := (Bool.toNat_le b).trans_lt wide
  have read := exec_loadWordAt (s := d) (base := 4) (index := 3) (dst := 8) (tmp := 10)
    (a := q) (i := i) row idx room valid bit
  let u := x * b.toNat
  refine ⟨_,load.seq <| read.seq <| thenDo 3 (exec_toField (i := b.toNat) rfl valid) <|
    thenDo 2 (exec_mul (x := x) (y := b.toNat) rfl rfl) <|
    thenDo 1 (exec_add (x := u) (y := u) rfl rfl)
      (exec_sub (x := u+u) (y := x) rfl rfl),?_,idx,?_,rfl⟩
  · change Sum.inr (α := ℕ) (u+u-x) = .inr (x * SC.sg b)
    cases b <;> simp [u, SC.sg]
  intro j hj
  obtain ⟨_,h8,h9,h10,_⟩ := protected_ne hj
  simp [d,Data.set,h8,h9,h10]

private theorem signRow_spec {x : Vec m} (bound : Bounds s m) (base : s.regs 16 = .inl a)
    (row : s.regs 4 = .inl q) (coeff : Holds s a x) (bits : BitRow s q σ)
    (gap : a+m ≤ q) (room : q+m < 2^w) (wide : 1 < 2^w) :
    ∃ t, Exec w (update signCell) s t (1+(m*13+2)) ∧ Writes w (update signCell) s q m ∧
      Holds t q (fun e => x e * SC.sg (σ e)) ∧ Keep s t ∧ Outside s t q m := by
  apply update_spec (b := 8) bound row (by omega) room.le rfl
  intro e d h
  exact signCell_spec ((h.keep _ (by decide)).trans base) ((h.keep _ (by decide)).trans row)
    h.idx ((h.rest _ (.inl (by omega))).trans (coeff e))
    ((h.rest _ (.inr le_rfl)).trans (bits e)) (by omega) (by omega) wide

private def locate : Block :=
  .seq COO.locate <| .seq (.op (.load 14 14)) <|
  .seq (.op (.alu .wordAdd 16 ![12,1])) <| .seq (.op (.alu .wordAdd 16 ![16,1]))
    (.op (.copy 4 20))

private structure Located (G : Graph n m) (ε : ℝ) (q : ℕ) (s : D) : Prop extends Bounds s m where
  rows : s.regs 7 = .inl 1
  cols : s.regs 5 = .inl (COO.columns m)
  values : s.regs 6 = .inl (COO.weights m)
  vertices : s.regs 14 = .inl n
  base : s.regs 16 = .inl (COO.width m+2)
  row : s.regs 4 = .inl q
  arrays : COO.Arrays s 1 (COO.columns m) (COO.weights m) G.inUnits.coords
  coeff : Holds s (COO.width m+2) (coefficients G ε)

theorem unpack_prepared (data : OutputsSlice s.mem 0 (preparedEnc.encode (prepared G ε))) :
    s.mem 0 = .inl m ∧ s.mem (COO.height m) = .inl n ∧
    COO.Arrays s 1 (COO.columns m) (COO.weights m) G.inUnits.coords ∧
    Holds s (COO.width m+2) (coefficients G ε) := by
  obtain ⟨graph,vector⟩ := MatrixAlgorithms.split
    (l := Edges.unitEnc.encode (⟨n,m,G.inUnits⟩,G.unitWeight))
    (r := vectorEnc.encode (List.ofFn (coefficients G ε))) data
  rw [unit_length,zero_add,vector_slice] at vector
  change OutputsSlice s.mem 0 ((G.inUnits.cells ++ [Sum.inl (β := ℝ) n]) ++
    [Sum.inr (α := ℕ) G.unitWeight]) at graph
  rw [List.append_assoc] at graph
  obtain ⟨triples,last⟩ := MatrixAlgorithms.split (l := G.inUnits.cells)
    (r := [.inl n,.inr G.unitWeight]) graph
  rw [Graph.cells,COO.triples_length,zero_add,outputsSlice_cons] at last
  obtain ⟨len,mat⟩ := COO.unpack_arrays (A := G.inUnits.coords) triples
  simp only [zero_add] at mat
  exact ⟨len,last.1,mat,vector.2⟩

private theorem locate_spec (zero : s.regs 0 = .inl 0) (row : s.regs 20 = .inl q)
    (data : OutputsSlice s.mem 0 (preparedEnc.encode (prepared G ε)))
    (gap : COO.width m+2+m ≤ q) (fit : q < 2^w) (hn : n < 2^w) :
    ∃ t, Exec w locate s t 14 ∧ Located G ε q t ∧ t.mem = s.mem := by
  obtain ⟨len,num,mat,coeff⟩ := unpack_prepared data
  obtain ⟨d,run,h,mem⟩ := COO.locate_spec zero len (by omega : COO.width m < 2^w)
  have read := exec_read (dst := 14) h.h ((congrFun mem _).trans num)
    (by unfold COO.width at gap; omega : COO.height m < 2^w) (decide_eq_true hn)
  have src := (Frame.saved run.within 20 (by decide)).trans row
  refine ⟨_,run.seq <| read.seq <|
    thenDo 2 (exec_wordAdd (u := COO.width m) (v := 1) (by exact h.w) (by exact h.one) (by omega)) <|
    thenDo 1 (exec_wordAdd (u := COO.width m+1) (v := 1) rfl (by exact h.one) (by omega))
      (exec_copy (n := q) (by exact src) fit),
    ⟨⟨h.one,h.len⟩,h.row,h.col,h.val,rfl,rfl,rfl,?_,?_⟩,mem⟩
  · exact ⟨fun i => (congrFun mem _).trans (mat.row i),
      fun i => (congrFun mem _).trans (mat.col i),fun i => (congrFun mem _).trans (mat.weight i)⟩
  exact fun i => (congrFun mem _).trans (coeff i)

private def pointers : Block :=
  .seq (.op (.copy 12 4)) <| .seq (.op (.copy 4 21)) (.op (.copy 13 21))

/-- The caller selects the bit row in register 20 and the vertex destination
in 21. The destination can follow a whole table of unread bit rows. -/
def makeDemand : Block :=
  .seq locate <| .seq (update signCell) <| .seq pointers Edges.transposeBody

theorem makeDemand_spec (zero : s.regs 0 = .inl 0)
    (row : s.regs 20 = .inl q) (dst : s.regs 21 = .inl p)
    (data : OutputsSlice s.mem 0 (preparedEnc.encode (prepared G ε)))
    (bits : BitRow s q σ)
    (gap : COO.width m+2+m ≤ q) (sep : q+m ≤ p) (room : p+n < 2^w) :
    ∃ t, ExecWithin w makeDemand s t (4*n+36*m+30) ∧
      Holds t p (signed G.inUnits (coefficients G ε) σ) ∧
      WritesIn w makeDemand s (Set.Ico q (q+m) ∪ Set.Ico p (p+n)) ∧
      t.regs 0 = .inl 0 ∧ t.regs 20 = .inl q ∧ t.regs 21 = .inl p := by
  obtain ⟨d,setup,h,mem⟩ := locate_spec zero row data gap (by omega : q < 2^w) (by omega)
  obtain ⟨u,signs,writing,signedRow,k,rest⟩ := signRow_spec h.toBounds h.base h.row h.coeff
    (σ := σ) (fun i => (congrFun mem _).trans (bits i)) gap (by omega : q+m < 2^w) (by omega)
  have dest := (k 21 (by decide)).trans ((Frame.saved setup.within 21 (by decide)).trans dst)
  let v := ((u.set 12 (.inl q)).set 4 (.inl p)).set 13 (.inl p)
  have ptr : Exec w pointers u v 3 :=
    thenDo 2 (exec_copy ((k 4 (by decide)).trans h.row) (by omega)) <|
    thenDo 1 (exec_copy (n := p) (by exact dest) (by omega))
      (exec_copy (n := p) (by exact dest) (by omega))
  let x := fun e => coefficients G ε e * SC.sg (σ e)
  have table : Edges.Table G.inUnits x w 1 (COO.columns m) (COO.weights m) q p v := by
    refine ⟨⟨⟨(k 1 (by decide)).trans h.one,(k 2 (by decide)).trans h.len⟩,
      (k 7 (by decide)).trans h.rows,(k 5 (by decide)).trans h.cols,
      (k 6 (by decide)).trans h.values,rfl,rfl⟩,h.arrays.keep rest ?_ ?_ ?_,signedRow,
      ?_,?_,?_,sep,by omega⟩
    all_goals
      simp only [COO.width,COO.height,COO.weights,COO.columns] at gap ⊢
      omega
  obtain ⟨t,scatter,write,out,_⟩ := Edges.both_spec (Edges.source_values G.inUnits x)
    (Edges.target_values G.inUnits x).neg table rfl ((k 14 (by decide)).trans h.vertices) room
  have run : ExecWithin w makeDemand s t (4*n+36*m+30) :=
    (setup.within.seq (signs.within.seq (ptr.within.seq scatter))).mono (by omega)
  refine ⟨_,run,?_,AtOps.seq setup.within (WritesIn.read (by decide))
    (WritesIn.seq signs.within writing (AtOps.seq ptr.within (WritesIn.read (by decide)) write)),
    (Frame.saved run 0 (by decide)).trans zero,(Frame.saved run 20 (by decide)).trans row,
    (Frame.saved run 21 (by decide)).trans dst⟩
  rw [signed, Graph.transpose_apply]
  exact out

end GraphAlgorithms.Graph.Resistance

import Algorithms.Laplacian.Resistance.Theory.Units
import Algorithms.Matrix.RowMajor.Array
import Algorithms.Matrix.Vector.Dot

/-! Read the mean squared drop across two vertex columns of a row-major
potential table. Even a zero-row table returns the total field quotient
without faulting. The read-only code is shared by pair and edge queries. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m r p w : ℕ} {s : D} {u v : Fin n} {Y : Dense.Mat r n}

private def squareDrop : Block :=
  .seq (.op (.alu .wordMul 10 ![3,12])) <| .seq (.op (.alu .wordAdd 10 ![13,10])) <|
  .seq (loadAt 8 8 10 14) <| .seq (loadAt 9 9 10 15) <|
  .seq (.op (.alu .sub 8 ![8,9])) (.op (.alu .mul 8 ![8,8]))

structure Columns (n r p : ℕ) (s : D) : Prop extends Bounds s r where
  vertices : s.regs 12 = .inl n
  base : s.regs 13 = .inl p

private theorem squareDrop_spec (h : Columns n r p s)
    (left : s.regs 14 = .inl u.val) (right : s.regs 15 = .inl v.val)
    (hn : n < 2^w) (hr : r < 2^w) (data : ArrayAt s w p (Dense.flat Y))
    (i : Fin r) (idx : s.regs 3 = .inl i.val) :
    ∃ t, ExecWithin w squareDrop s t 8 ∧ t.regs 8 = .inr ((Y i u-Y i v)^2) ∧
      t.regs 3 = .inl i.val ∧ t.regs 11 = s.regs 11 ∧ Keep s t ∧ t.mem = s.mem := by
  have row := Dense.rowAt data i
  have fit := row.fit
  let z := Y i u-Y i v
  have run : Exec w squareDrop s _ 8 :=
    thenDo 7 (exec_wordMul idx h.vertices (i.isLt.trans hr) hn (by omega)) <|
    thenDo 6 (exec_wordAdd (u := p) (v := i.val*n) (by exact h.base) rfl (by omega)) <|
    thenDo 4 (exec_loadFieldAt (a := p+i.val*n) (i := u.val) rfl (by exact left)
      (by omega) (row.cell u)) <|
    thenDo 2 (exec_loadFieldAt (a := p+i.val*n) (i := v.val) (by rfl) (by exact right)
      (by omega) (row.cell v)) <|
    thenDo 1 (exec_sub (x := Y i u) (y := Y i v) rfl rfl) (exec_mul (x := z) (y := z) rfl rfl)
  refine ⟨_,run.within,by rw [sq]; rfl,idx,rfl,?_,rfl⟩
  intro j hj
  obtain ⟨_,h8,h9,h10,_⟩ := protected_ne hj
  simp [Data.set,h8,h9,h10]

def measure : Block :=
  .seq (reduce squareDrop) <| .seq (.op (.alu .toField 9 ![2])) (checkedDiv 11 9 10)

theorem measure_spec (h : Columns n r p s)
    (left : s.regs 14 = .inl u.val) (right : s.regs 15 = .inl v.val)
    (hn : n < 2^w) (hr : r < 2^w) (data : ArrayAt s w p (Dense.flat Y)) :
    ∃ t, ExecWithin w measure s t (12*r+9) ∧ t.regs 11 = .inr (estimate Y u v) ∧
      Keep s t ∧ t.mem = s.mem := by
  have eval (i : Fin r) (d : D) (k : Keep s d) (mem : d.mem = s.mem) (idx : d.regs 3 = .inl i.val) :=
    squareDrop_spec (u := u) (v := v) (Y := Y) (p := p) (s := d)
      ⟨⟨(k 1 (by decide)).trans h.one,(k 2 (by decide)).trans h.len⟩,
        (k 12 (by decide)).trans h.vertices,(k 13 (by decide)).trans h.base⟩
      ((k 14 (by decide)).trans left) ((k 15 (by decide)).trans right) hn hr
      ⟨data.fit,fun j => (congrFun mem _).trans (data.cell j)⟩ i idx
  obtain ⟨d,run,value,k,mem⟩ := reduce_spec _ h.toBounds hr eval
  have cast := exec_toField (dst := 9) ((k 2 (by decide)).trans h.len) hr
  obtain ⟨t,div,result,_,rest⟩ := checkedDiv_spec (s := d.set 9 (.inr r)) (a := 11) (b := 9)
    (flag := 10) (x := ∑ i, (Y i u-Y i v)^2) (y := r) w value rfl (by decide) (by decide)
  refine ⟨_,(run.seq (cast.seq div).within).mono (by omega),result,?_,
    funext fun j => (rest.mem j (by simp)).trans (congrFun mem _)⟩
  intro j hj
  obtain ⟨_,_,h9,h10,h11⟩ := protected_ne hj
  exact (rest.reg j (by simp [h10,h11])).trans ((Function.update_of_ne h9 _ _).trans (k j hj))

def queryPair : Block := .seq measure (.op (.alu .div 11 ![11,16]))

/-- Return a query in the original graph's units. Linear in the number of
rows, it neither scans the edge arrays nor writes any auxiliary cells. -/
theorem queryPair_spec (G : Graph n m) (h : Columns n r p s)
    (left : s.regs 14 = .inl u.val) (right : s.regs 15 = .inl v.val)
    (unit : s.regs 16 = .inr G.unitWeight)
    (hn : n < 2^w) (hr : r < 2^w) (data : ArrayAt s w p (Dense.flat Y)) :
    ∃ t, ExecWithin w queryPair s t (12*r+10) ∧
      t.regs 11 = .inr (estimate Y u v / G.unitWeight) ∧ Keep s t ∧ t.mem = s.mem := by
  obtain ⟨d,run,value,k,mem⟩ := measure_spec h left right hn hr data
  have div := exec_div (dst := 11) (w := w) value ((k 16 (by decide)).trans unit) G.unitWeight_pos.ne'
  exact ⟨_,run.seq div.within,rfl,
    fun j hj => (Function.update_of_ne (protected_ne hj).2.2.2.2 _ _).trans (k j hj),mem⟩

end GraphAlgorithms.Graph.Resistance

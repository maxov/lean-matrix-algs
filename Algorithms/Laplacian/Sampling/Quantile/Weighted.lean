import Algorithms.Laplacian.Sampling.Quantile.Tickets
import Algorithms.Matrix.Indexed.GatherScatter
import Algorithms.Matrix.RowMajor.Output

/-! Construct a single unnormalized cumulative table and use it for
all lookups. Return both the index list and the total for reweighting. -/
noncomputable section
namespace GraphAlgorithms.Quantile.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
variable {n k R w a q r : ℕ} {v : Vec n} {s : D}

structure DrawArgs (s : D) (n k R a q r : ℕ) : Prop extends Bounds s n where
  out : s.regs 4 = .inl r
  tape : s.regs 5 = .inl q
  table : s.regs 6 = .inl r
  src : s.regs 15 = .inl a
  count : s.regs 16 = .inl k
  resolution : s.regs 17 = .inr R

private def prepareSearch : Block :=
  .seq (.op (.copy 15 2)) <| .seq (.op (.alu .wordAdd 4 ![4,2])) <|
  .seq (.op (.copy 18 4)) <| .seq (.op (.copy 2 16)) (Dense.putWord 2)

private theorem prepareSearch_spec (h : DrawArgs s n k R a q r)
    (room : r+n+1+k < 2^w) :
    ∃ t, Exec w prepareSearch s t 6 ∧ SearchArgs t n k R q r ∧
      t.regs 4 = .inl (r+n+1) ∧ t.regs 7 = s.regs 7 ∧ t.regs 18 = .inl (r+n) ∧
      (∀ i : Reg, 19 ≤ i.val → t.regs i = s.regs i) ∧
      t.mem (r+n) = .inl k ∧ Outside s t (r+n) 1 := by
  refine ⟨_,thenDo 5 (exec_copy h.len (by omega)) <|
    thenDo 4 (exec_wordAdd (u := r) (v := n) (by exact h.out) (by exact h.len) (by omega)) <|
    thenDo 3 (exec_copy (n := r+n) rfl (by omega)) <|
    thenDo 2 (exec_copy (n := k) (by exact h.count) (by omega))
      (Dense.put_spec (p := r+n) (v := k) rfl (by exact h.one) rfl (by omega) (by omega)),
    ⟨⟨h.one,rfl⟩,h.tape,h.table,rfl,h.count,h.resolution⟩,rfl,rfl,rfl,?_,?_,?_⟩
  · intro i hi
    have ne : i ≠ 4 ∧ i ≠ 15 ∧ i ≠ 18 ∧ i ≠ 2 :=
      (by decide : ∀ i : Reg, 19 ≤ i.val → i ≠ 4 ∧ i ≠ 15 ∧ i ≠ 18 ∧ i ≠ 2) i hi
    simp [Data.set,Data.write,ne.1,ne.2.1,ne.2.2.1,ne.2.2.2]
  · simp [Data.set,Data.write]
  intro i hi
  simp [Data.set,Data.write,show i ≠ r+n by omega]

def weighted : Block :=
  .seq cumulative (.seq prepareSearch (update findTicket))

def drawTime (n k : ℕ) := 9*n+k*(10*Nat.clog 2 n+17)+13

theorem weighted_spec (h : DrawArgs s n k R a q r) (data : Holds s a v)
    (hn : 0 < n) (nn : ∀ e, 0 ≤ v e) (pos : 0 < ∑ e, v e)
    (x : Fin k → Fin R) (tape : ∀ i, s.mem (q+i.val) = .inl (x i).val)
    (sep : a+n ≤ r) (cap : q+k ≤ r) (room : r+n+1+k < 2^w) (radix : R < 2^w) :
    ∃ t, ExecWithin w weighted s t (drawTime n k) ∧
      OutputsSlice t.mem (r+n) (indexEnc.encode (indices (ticket hn v ∘ x))) ∧
      (∀ i, 0 < v (ticket hn v (x i))) ∧ t.regs 7 = .inr (∑ e, v e) ∧
      t.regs 1 = .inl 1 ∧ t.regs 16 = .inl k ∧ t.regs 18 = .inl (r+n) ∧
      (∀ i : Reg, 19 ≤ i.val → t.regs i = s.regs i) ∧ Outside s t r (n+1+k) := by
  obtain ⟨d,scan,cells,total,keep,fr⟩ := cumulative_spec h.toBounds h.out h.src data sep
    (by omega : r+n < 2^w)
  have hd : DrawArgs d n k R a q r :=
    ⟨⟨(keep _ (by decide)).trans h.one,(keep _ (by decide)).trans h.len⟩,
     (keep _ (by decide)).trans h.out,(keep _ (by decide)).trans h.tape,
     (keep _ (by decide)).trans h.table,(keep _ (by decide)).trans h.src,
     (keep _ (by decide)).trans h.count,(keep _ (by decide)).trans h.resolution⟩
  obtain ⟨b,prep,args,out,value,ret,saved,len,other⟩ := prepareSearch_spec hd room
  obtain ⟨t,run,result,sum,live,rest⟩ := tickets_spec args out (value.trans total)
    (fun i => (other _ (by omega)).trans (cells i)) hn nn pos x
    (fun i => (other _ (by omega)).trans ((fr _ (by omega)).trans (tape i)))
    (by omega) (by omega) room (by omega) radix
  refine ⟨t,(scan.seq (prep.within.seq run)).mono (by unfold drawTime; omega),
    index_slice.mpr ⟨(rest _ (by omega)).trans len, fun i => (result i).1⟩,
    fun i => (result i).2,by simpa [cum] using sum,(live _ (by decide)).trans args.one,
    (live _ (by decide)).trans args.count,(live _ (by decide)).trans ret,?_,?_⟩
  · intro i hi
    have ok : Live i := (by decide : ∀ i : Reg, 19 ≤ i.val → Live i) i hi
    exact (live i ok).trans ((saved i hi).trans (keep i ok))
  intro i hi
  exact (rest _ (by omega)).trans ((other _ (by omega)).trans (fr _ (by omega)))

end GraphAlgorithms.Quantile.Machine

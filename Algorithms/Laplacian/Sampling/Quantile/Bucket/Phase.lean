import Algorithms.Laplacian.Sampling.Quantile.Bucket.Lookup
import Algorithms.Laplacian.Sampling.Quantile.Run

/-! Read a row of radix-M tickets and emit exactly the original quantile
indices. Both the weighted and uniform cases use the same supplied tape. -/
namespace GraphAlgorithms.Quantile.Machine.Bucket
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic GraphAlgorithms.Elim.Incidence
noncomputable section
variable {M N n w p q r : ℕ} {s t : D} {a : Input} {b : Bool}

theorem Capacity.keep (h : Capacity N M w n s) (k : Kept s t) : Capacity N M w n t :=
  ⟨⟨(k 1 (by decide)).trans h.one,(k 2 (by decide)).trans h.len⟩,
    (k 23 (by decide)).trans h.dim,(k 19 (by decide)).trans h.size,
    h.small,h.product,h.wide,h.rows⟩

def ticket (a : Input) (b : Bool) (j : Fin a.n) : Ticket := ⟨_,a.unit b j⟩

structure Row (N M : ℕ) (a : Input) (b : Bool) (q : ℕ) (s : D) : Prop where
  high : ∀ j, s.mem (q+j.val) = .inl (digit M (ticket a b j))
  low : ∀ j, s.mem (q+offset N M+j.val) = .inr (fraction M (ticket a b j)).val

theorem Row.keep (h : Row N M a b q s) (mem : ∀ i, i < q+offset N M+a.n → t.mem i = s.mem i) :
    Row N M a b q t :=
  ⟨fun j => (mem _ (by omega)).trans (h.high j),fun j => (mem _ (by omega)).trans (h.low j)⟩

def element (b : Bool) : Block := if b then read else .seq read weighted

def extra (a : Input) (b : Bool) (i : Fin a.n) :=
  if b then 0 else skips a.w (a.pick false i)

private theorem uniform (a : Input) (j : Fin a.n) :
    bucket (ticket a true j) a.n = (a.pick true j).val := by
  have bin := a.pick_spec true j
  unfold InBin at bin
  rw [grid a _ (a.pick true j).isLt.le,grid a _ le_rfl,grid a _ (a.pick true j).isLt,
    Nat.cast_succ] at bin
  exact (Nat.floor_eq_iff (mul_nonneg (a.unit true j).1 (Nat.cast_nonneg _))).mpr bin

private theorem element_spec (h : Capacity N M w a.n s)
    (zero : s.regs 0 = .inl 0) (ptr : s.regs 6 = .inl p)
    (keys : Holds s p (cdf a.w)) (table : Table a.w (base p a.n) s)
    (total : s.regs 7 = .inr (cum a.w a.n)) (src : s.regs 5 = .inl (q+offset N M))
    (row : Row N M a b q s) (j : Fin a.n) (idx : s.regs 3 = .inl j.val)
    (sep : q+offset N M+a.n ≤ p) (fit : p+4*a.n+3 < 2^w) :
    ∃ t, ExecWithin w (element b) s t (48+7*extra a b j) ∧
      t.regs 8 = .inl (a.pick b j).val ∧ Frame {i | 8 ≤ i.val ∧ i.val ≤ 14} ∅ s t := by
  obtain ⟨d,rd,slot,val,f⟩ := read_spec h idx src (by omega) j.isLt (row.high j) (row.low j)
  suffices ∃ t, ExecWithin w (element b) s t (48+7*extra a b j) ∧
      t.regs 8 = .inl (a.pick b j).val by
    obtain ⟨t,run,out⟩ := this
    exact ⟨_,run,out,Frame.scratch run _ (by cases b <;> decide)⟩
  cases b
  · obtain ⟨t,we,out⟩ := weighted_spec (s := d) (w := w) (u := ticket a false j)
      ⟨(f.reg 1 (by decide)).trans h.one,(f.reg 2 (by decide)).trans h.len⟩
      ((f.reg 0 (by decide)).trans zero) ((f.reg 6 (by decide)).trans ptr)
      (fun i => (congrFun f.mem_eq _).trans (keys i))
      (fun i hi => (congrFun f.mem_eq _).trans (table i hi))
      ((f.reg 7 (by decide)).trans total) slot val a.pos (a.pick_spec false j) fit
    rw [show 48+7*extra a false j = 21+(7*skips a.w (a.pick false j)+27) by
      simp [extra]; omega]
    exact ⟨_,rd.seq we,out⟩
  rw [uniform] at slot
  exact ⟨_,rd.mono (by omega),slot⟩

private def bill (a : Input) (b : Bool) (i : ℕ) :=
  53*i + 7*∑ j : Fin a.n, if j.val < i then extra a b j else 0

private theorem increment (a : Input) (b : Bool) (i : Fin a.n) :
    48+7*extra a b i+5+bill a b i.val ≤ bill a b (i.val+1) := by
  have eq (j : Fin a.n) : (if j.val < i.val+1 then extra a b j else 0) =
      (if j.val < i.val then extra a b j else 0) + (if j = i then extra a b j else 0) := by
    split_ifs <;> omega
  simp only [bill,eq,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  omega

def phase (b : Bool) : Block := .seq (.op (.const 8 (.word 0))) (update (element b))
def price (a : Input) (b : Bool) := 53*a.n + 7*(∑ i, extra a b i) + 4

theorem phase_spec (h : Capacity N M w a.n s) (zero : s.regs 0 = .inl 0)
    (ptr : s.regs 6 = .inl p) (keys : Holds s p (cdf a.w)) (table : Table a.w (base p a.n) s)
    (total : s.regs 7 = .inr (cum a.w a.n)) (src : s.regs 5 = .inl (q+offset N M))
    (row : Row N M a b q s) (dst : s.regs 4 = .inl r)
    (sep : q+offset N M+a.n ≤ p) (lo : p+a.n ≤ r) (hi : r+a.n ≤ base p a.n)
    (fit : p+4*a.n+3 < 2^w) :
    ∃ t, ExecWithin w (phase b) s t (price a b) ∧ Indices t r (a.pick b) ∧
      t.regs 7 = .inr (cum a.w a.n) ∧ Kept s t ∧ Outside s t r a.n := by
  let y := s.set 8 (.inl 0)
  let cursor := fun i : ℕ => if h : 0 < i ∧ i ≤ a.n then
    (a.pick b ⟨i-1,by omega⟩).val else 0
  have move (j : Fin a.n) : cursor (j.val+1) = (a.pick b j).val := by simp [cursor,j.isLt]
  have room : base p a.n < 2^w := by unfold base; omega
  have keep : Kept s y := fun i hi => Function.update_of_ne
    (show i ≠ 8 by rintro rfl; revert hi; decide) _ _
  have step (j : Fin a.n) (d : D)
      (hd : State y r (fun i => .inl (a.pick b i).val) (fun _ => cum a.w a.n) j.val d)
      (_ : d.regs 8 = .inl (cursor j.val)) :
      ∃ e z, ExecWithin w (element b) d e z ∧ e.regs 8 = .inl (a.pick b j).val ∧
        e.regs 7 = .inr (cum a.w a.n) ∧ e.regs 3 = .inl j.val ∧ Kept d e ∧ e.mem = d.mem ∧
        z+5+bill a b j.val ≤ bill a b (j.val+1) := by
    have kd : Kept s d := fun i h => (hd.keep i h).trans (keep i h)
    obtain ⟨e,run,out,fr⟩ := element_spec (h.keep kd) ((kd 0 (by decide)).trans zero)
      ((kd 6 (by decide)).trans ptr) (fun i => (hd.rest _ (by omega)).trans (keys i))
      (fun i h => (hd.rest _ (by omega)).trans (table i h)) hd.value
      ((kd 5 (by decide)).trans src) (row.keep (fun i h => hd.rest _ (by omega))) j hd.idx sep fit
    exact ⟨_,_,run,out,(fr.reg 7 (by decide)).trans hd.value,(fr.reg 3 (by decide)).trans hd.idx,
      fun i hi => fr.reg i (by simp; unfold Live at hi; omega),fr.mem_eq,increment a b j⟩
  obtain ⟨t,run,out,sum,kt,rest⟩ := fill (s := y) (out := fun i => (a.pick b i).val)
    cursor (bill a b) (fun i => (a.pick b i).isLt.trans (by omega))
    ⟨h.one,h.len⟩ dst total (by omega) (by omega) (by simp [cursor,y,Data.set]) move step
  have eq : price a b = 1+(bill a b a.n+3) := by
    simp [price,bill]; omega
  rw [eq]
  exact ⟨_,(exec_word (Nat.two_pow_pos w)).within.seq run,out,sum,
    fun i hi => (kt _ hi).trans (keep _ hi),rest⟩

end
end GraphAlgorithms.Quantile.Machine.Bucket

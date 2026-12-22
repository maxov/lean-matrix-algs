import Algorithms.Laplacian.Sampling.Quantile.Bucket.Fill

/-! Construct a table of n bucket starts and the end sentinel n in
a single pass over the cumulative weights. Empty inputs skip division. -/
namespace GraphAlgorithms.Quantile.Machine.Bucket
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {n w p q : ℕ} {s : D} {v : Vec n}

theorem start_lt (pos : ∀ i, 0 < v i) (i : Fin n) : start v i.val < n := by
  have hn := Nat.zero_lt_of_lt i.isLt
  have width_pos : 0 < width v := by
    rw [width,last]
    have := CliqueSample.total_pos v hn pos
    positivity
  have h := mul_lt_mul_of_pos_right (by exact_mod_cast i.isLt : (i.val:ℝ) < n) width_pos
  rw [show (n:ℝ) * width v = cum v n from mul_div_cancel₀ _ (by exact_mod_cast hn.ne')] at h
  let j : Fin n := ⟨n-1,by omega⟩
  have eq : j.val+1 = n := by unfold j; simp; omega
  exact ((start_iff v pos i.val j).mpr (by rw [eq]; exact h)).trans_lt j.isLt

theorem start_zero (pos : ∀ i, 0 < v i) : start v 0 = 0 := by
  by_cases h : 0 < n
  · let j : Fin n := ⟨0,h⟩
    apply Nat.eq_zero_of_le_zero
    apply (start_iff v pos 0 j).mpr
    rw [Quantile.succ]
    simpa [j,Quantile.first] using pos j
  have := start_le v 0
  omega

def threshold : Block :=
  .seq (.op (.alu .toField 11 ![2])) <|
  .seq (.op (.alu .div 11 ![7,11])) <|
  .seq (.op (.alu .toField 13 ![3])) <|
  .seq (.op (.alu .mul 13 ![13,11])) seek

def tabulate : Block :=
  .seq (.op (.const 8 (.word 0))) <| .seq (update threshold) (storeAt 2 10 4 2)

def Table (v : Vec n) (q : ℕ) (s : D) := ∀ i, i ≤ n → s.mem (q+i) = .inl (start v i)

theorem tabulate_spec (pos : ∀ i, 0 < v i) (h : Bounds s n)
    (ptr : s.regs 6 = .inl p) (data : Holds s p (cdf v))
    (dst : s.regs 4 = .inl q) (total : s.regs 7 = .inr (cum v n)) (sep : p+n ≤ q)
    (fit : q+n < 2^w) :
    ∃ t, ExecWithin w tabulate s t (26*n+6) ∧ Table v q t ∧
      t.regs 7 = .inr (cum v n) ∧ Kept s t ∧ Outside s t q (n+1) := by
  let a := s.set 8 (.inl 0)
  let cursor := fun j : ℕ => start v (j-1)
  let bill := fun j : ℕ => 19*j + 7*cursor j
  let out := fun j : Fin n => start v j.val
  have step (j : Fin n) (d : D)
      (hd : State a q (fun i => .inl (out i)) (fun _ => cum v n) j.val d)
      (left : d.regs 8 = .inl (cursor j.val)) :
      ∃ e b, ExecWithin w threshold d e b ∧ e.regs 8 = .inl (out j) ∧
        e.regs 7 = .inr (cum v n) ∧ e.regs 3 = .inl j.val ∧ Kept d e ∧ e.mem = d.mem ∧
        b+5+bill j.val ≤ bill (j.val+1) := by
    have hn := Nat.zero_lt_of_lt j.isLt
    let b := d.set 11 (.inr (n:ℝ))
    let c := b.set 11 (.inr (width v))
    let f := c.set 13 (.inr (j.val:ℝ))
    let g := f.set 13 (.inr (j.val * width v))
    have len := (hd.keep 2 (by decide)).trans h.len
    have cast := exec_toField (dst := 11) len (by omega : n < 2^w)
    have div := exec_div (s := b) (dst := 11) (a := 7) (b := 11) (w := w)
      (x := cum v n) (y := (n:ℝ)) hd.value rfl (by positivity)
    have idx := exec_toField (s := c) (a := 3) (dst := 13) (i := j.val)
      hd.idx (by omega : j.val < 2^w)
    have mul := exec_mul (s := f) (dst := 13) (a := 13) (b := 11) (w := w)
      (x := (j.val:ℝ)) (y := width v) rfl rfl
    have le : cursor j.val ≤ out j := start_mono v pos (Nat.sub_le ..)
    obtain ⟨t,run,endpos,_⟩ := seek_spec (w := w) (s := g) (p := p) (v := v)
      ⟨(hd.keep 1 (by decide)).trans h.one,len⟩ ((hd.keep 6 (by decide)).trans ptr)
      (fun i => (hd.rest _ (by omega)).trans (data i)) (x := j.val * width v) rfl left
      (by omega) le (start_lt pos j) (fun i => (start_iff v pos j.val i).symm)
    have all : ExecWithin w threshold d t (4+(7*(out j-cursor j.val)+10)) := by
      rw [show ∀ z : ℕ, 4+z = 1+(1+(1+(1+z))) by omega]
      exact cast.within.seq (div.within.seq (idx.within.seq (mul.within.seq run)))
    have fr := Frame.scratch all {8,9,11,12,13} (by decide)
    refine ⟨_,_,all,endpos,(fr.reg 7 (by decide)).trans hd.value,
      (fr.reg 3 (by decide)).trans hd.idx,?_,fr.mem_eq,?_⟩
    · exact fun i hi => fr.reg i ((show ∀ k : Reg, Live k → k ∉ ({8,9,11,12,13} : Set Reg)
        by decide) i hi)
    have eq : cursor (j.val+1) = out j := rfl
    unfold bill
    omega
  obtain ⟨d,run,entries,sum,keep,rest⟩ := fill (s := a) (out := out) cursor bill
    (fun j => (start_lt pos j).trans (by omega)) ⟨h.one,h.len⟩ dst total (by omega) fit.le
    (by unfold cursor; rw [Nat.zero_sub,start_zero pos]; rfl) (fun _ => rfl) step
  have endptr := (keep 4 (by decide)).trans dst
  have len := (keep 2 (by decide)).trans h.len
  have save := exec_storeWordAt (src := 2) (tmp := 10) endptr len fit (by decide) len (by omega)
  have hb : bill n ≤ 26*n := by
    unfold bill cursor
    have := start_le v (n-1)
    omega
  refine ⟨_,((exec_word (Nat.two_pow_pos w)).within.seq
    (run.seq save.within)).mono (by omega),?_,sum,?_,?_⟩
  · intro i hi
    rcases hi.eq_or_lt with rfl|lt
    · simp [Data.write,start_at_end v pos]
    exact (Function.update_of_ne (show q+i ≠ q+n by omega) _ _).trans (entries ⟨i,lt⟩)
  · intro j hj
    have ne : j ≠ 10 ∧ j ≠ 8 := by constructor <;> rintro rfl <;> revert hj <;> decide
    simp [Data.write,Data.set,ne.1,keep j hj,a,ne.2]
  intro i hi
  exact (Function.update_of_ne (show i ≠ q+n by omega) _ _).trans (rest _ (by omega))

end
end GraphAlgorithms.Quantile.Machine.Bucket

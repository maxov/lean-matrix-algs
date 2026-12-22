import Algorithms.Laplacian.Elimination.Theory.Incidence.Digit
import Algorithms.Laplacian.Sampling.Quantile.Bucket.Table

/-! Exact lookup of the uniform bucket of a supplied radix-M ticket.
The degree n is only known after scanning the live row. A word quotient
gives one of two possibilities and one field comparison resolves it. -/
namespace GraphAlgorithms.Quantile.Machine.Bucket
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic GraphAlgorithms.Elim.Incidence
noncomputable section
variable {n M N w i p : ℕ} {s : D} {u : Ticket}

def offset (N M : ℕ) := N*M + N*M + N

structure Capacity (N M w n : ℕ) (s : D) : Prop extends Bounds s n where
  dim : s.regs 23 = .inl N
  size : s.regs 19 = .inl M
  small : n ≤ M
  product : M*M < 2^w
  wide : M < 2^w
  rows : N < 2^w

def fetch : Block :=
  .seq (.op (.alu .wordMul 10 ![23,19])) <|
  .seq (.op (.alu .wordAdd 10 ![10,10])) <|
  .seq (.op (.alu .wordAdd 10 ![10,23])) <|
  .seq (.op (.alu .wordSub 10 ![5,10])) <|
  .seq (loadAt 8 8 10 3) (loadAt 13 13 5 3)

def quotient : Block :=
  .seq (.op (.alu .toField 11 ![8])) <|
  .seq (.op (.alu .add 13 ![11,13])) <|
  .seq (.op (.alu .toField 11 ![19])) <|
  .seq (.op (.alu .div 13 ![13,11])) <|
  .seq (.op (.alu .wordMul 8 ![8,2])) <|
  .seq (.op (.alu .wordDiv 8 ![8,19])) <|
  .seq (.op (.alu .wordAdd 9 ![8,1])) <|
  .seq (.op (.alu .toField 11 ![9])) <|
  .seq (.op (.alu .toField 12 ![2])) (.op (.alu .mul 12 ![13,12]))

def correct : Block :=
  .branch (.test .lt ![12,11]) (.op (.copy 8 8)) (.op (.copy 8 9))

def read : Block := .seq fetch (.seq quotient correct)

private theorem fetch_spec (h : Capacity N M w n s) (idx : s.regs 3 = .inl i)
    (ptr : s.regs 5 = .inl (p+offset N M)) (fit : p+offset N M+i < 2^w)
    (hi : i < n) (head : s.mem (p+i) = .inl (digit M u))
    (low : s.mem (p+offset N M+i) = .inr (fraction M u).val) :
    ∃ t, Exec w fetch s t 8 ∧ t.regs 8 = .inl (digit M u) ∧
      t.regs 13 = .inr (fraction M u).val := by
  have sm := (digit_lt M u ((Nat.zero_lt_of_lt hi).trans_le h.small)).trans h.wide
  have sub : p+offset N M - offset N M = p := Nat.add_sub_cancel ..
  unfold offset at fit
  refine ⟨_,thenDo 7 (exec_wordMul h.dim h.size h.rows h.wide (by omega)) <|
    thenDo 6 (exec_wordAdd (u := N*M) (v := N*M) rfl rfl (by omega)) <|
    thenDo 5 (exec_wordAdd (u := N*M+N*M) (v := N) rfl (by exact h.dim) (by omega)) <|
    thenDo 4 (exec_wordSub (i := p+offset N M) (j := offset N M)
      (by exact ptr) rfl (by unfold offset; omega) (Nat.le_add_left _ _)) <|
    thenDo 2 (exec_loadWordAt (a := p) (i := i) (by exact congrArg Sum.inl sub)
      (by exact idx) (by omega) sm (by exact head))
      (exec_loadFieldAt (a := p+offset N M) (i := i) (by exact ptr) (by exact idx)
        (by exact fit) (by exact low)),rfl,rfl⟩

private theorem quotient_spec (h : Capacity N M w n s) (hn : 0 < n)
    (head : s.regs 8 = .inl (digit M u)) (low : s.regs 13 = .inr (fraction M u).val) :
    let a := digit M u * n / M
    ∃ t, Exec w quotient s t 10 ∧ t.regs 8 = .inl a ∧ t.regs 9 = .inl (a+1) ∧
      t.regs 11 = .inr ((a+1:ℕ):ℝ) ∧ t.regs 12 = .inr (u.val*n) ∧
      t.regs 13 = .inr u.val ∧ a < n := by
  have pos := hn.trans_le h.small
  have sm := digit_lt M u pos
  have fit := sm.trans h.wide
  have len := h.small.trans_lt h.wide
  have mul := (Nat.mul_le_mul sm.le h.small).trans_lt h.product
  have lt : digit M u * n / M < n :=
    (Nat.div_lt_iff_lt_mul pos).mpr ((Nat.mul_lt_mul_of_pos_right sm hn).trans_eq (mul_comm ..))
  have eq := decode M u pos
  let y := (digit M u:ℝ) + (fraction M u).val
  refine ⟨_,thenDo 9 (exec_toField head fit) <|
    thenDo 8 (exec_add (x := (digit M u:ℝ)) (y := (fraction M u).val) rfl (by exact low)) <|
    thenDo 7 (exec_toField (i := M) (by exact h.size) h.wide) <|
    thenDo 6 (exec_div (x := y) (y := (M:ℝ)) rfl rfl (by positivity)) <|
    thenDo 5 (exec_wordMul (i := digit M u) (j := n) (by exact head) (by exact h.len) fit len mul) <|
    thenDo 4 (exec_wordDiv (i := digit M u*n) (j := M) rfl (by exact h.size) mul h.wide pos) <|
    thenDo 3 (exec_wordAdd (u := digit M u*n/M) (v := 1) rfl (by exact h.one) (by omega)) <|
    thenDo 2 (exec_toField (i := digit M u*n/M+1) rfl (by omega)) <|
    thenDo 1 (exec_toField (i := n) (by exact h.len) len)
      (exec_mul (x := y/M) (y := (n:ℝ)) rfl rfl),rfl,rfl,rfl,?_,?_,lt⟩
  · exact congrArg Sum.inr (congrArg (· * (n:ℝ)) eq)
  exact congrArg Sum.inr eq

theorem read_spec (h : Capacity N M w n s) (idx : s.regs 3 = .inl i)
    (ptr : s.regs 5 = .inl (p+offset N M)) (fit : p+offset N M+i < 2^w)
    (hi : i < n) (head : s.mem (p+i) = .inl (digit M u))
    (low : s.mem (p+offset N M+i) = .inr (fraction M u).val) :
    ∃ t, ExecWithin w read s t 21 ∧ t.regs 8 = .inl (bucket u n) ∧
      t.regs 13 = .inr u.val ∧ Frame {8,9,10,11,12,13} ∅ s t := by
  obtain ⟨d,get,a,b⟩ := fetch_spec h idx ptr fit hi head low
  have hp : Capacity N M w n d := by
    have fr := Frame.scratch get.within {8,10,13} (by decide)
    exact ⟨⟨(fr.reg 1 (by decide)).trans h.one,(fr.reg 2 (by decide)).trans h.len⟩,
      (fr.reg 23 (by decide)).trans h.dim,(fr.reg 19 (by decide)).trans h.size,
      h.small,h.product,h.wide,h.rows⟩
  have hn := Nat.zero_lt_of_lt hi
  obtain ⟨e,calcq,l,r,key,target,value,lt⟩ := quotient_spec hp hn a b
  have cmp := lt_eval w target key
  have len := h.small.trans_lt h.wide
  suffices ∃ t, ExecWithin w correct e t 3 ∧ t.regs 8 = .inl (bucket u n) ∧
      t.regs 13 = .inr u.val by
    obtain ⟨t,c,out,val⟩ := this
    have run : ExecWithin w read s t 21 := get.within.seq (calcq.within.seq c)
    exact ⟨_,run,out,val,Frame.scratch run _ (by decide)⟩
  rw [bucket_step M u hn h.small]
  dsimp only
  split <;> rename_i cond
  · exact ⟨_,.branch_pos (cmp.trans (by simp only [decide_eq_true cond]))
      ((exec_copy (dst := 8) l (lt.trans len)).within.mono (by decide : 1 ≤ 2)),rfl,value⟩
  exact ⟨_,.branch_neg (cmp.trans (by simp only [decide_eq_false cond]))
    (exec_copy (dst := 8) r (by omega)).within,rfl,value⟩

end
end GraphAlgorithms.Quantile.Machine.Bucket

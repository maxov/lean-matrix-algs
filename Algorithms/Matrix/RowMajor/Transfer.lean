import Algorithms.Machine.Algebraic.Transfer
import Algorithms.Machine.Algebraic.Arithmetic
import Algorithms.Matrix.RowMajor.Layout

/-! Transfer a row to a contiguous vector or write a vector into a column
of a row-major table. The selected row or column is in register eight. -/
noncomputable section
namespace MatrixAlgorithms.Dense
open RAMLib RAMLib.Algebraic Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {m n w p q j : ℕ} {s : Data real 9}

def rowSlots : Tabulate 9 := ⟨3,2,1,4,5,6,by decide,by decide⟩

def readRow (q p n : ℕ) : Code real 9 :=
  .seq (.op (.const 0 (.word q))) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.const 2 (.word n))) <| .seq (.op (.const 4 (.word p))) <|
  .seq (.op (.alu .wordMul 5 ![8,2])) <| .seq (.op (.alu .wordAdd 0 ![0,5])) (rowSlots.copy 0)

theorem readRow_spec {x : Vec n} (idx : s.regs 8 = .inl j) (one : 1 < 2^w) (fit : j < 2^w)
    (hp : p+n < 2^w) (hq : q+j*n+n ≤ p) (data : ∀ i, s.mem (q+j*n+i.val) = .inr (x i)) :
    ∃ t, Exec w (readRow q p n) s t (7*n+9) ∧ (∀ i, t.mem (p+i.val) = .inr (x i)) ∧
      t.regs 8 = .inl j ∧ ∀ a, a < p ∨ p+n ≤ a → t.mem a = s.mem a := by
  let d := (((s.set 0 (.inl q)).set 1 (.inl 1)).set 2 (.inl n)).set 4 (.inl p)
  let u := (d.set 5 (.inl (j*n))).set 0 (.inl (q+j*n))
  obtain ⟨t,run,_,out,keep,rest⟩ := rowSlots.copy_spec (s := u) (src := 0)
    (z := fun i => .inr (x i)) (fun i => i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 ∨ i = 8)
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
    (by omega : n < 2^w) hp.le (by omega) (.inl hq) data (fun _ => rfl)
  have size : n < 2^w := by omega
  have mul := exec_wordMul (s := d) (a := 8) (b := 2) (dst := 5) idx rfl fit size (by omega)
  have add := exec_wordAdd (x := d.set 5 (.inl (j*n))) (a := 0) (b := 5) (dst := 0)
    rfl rfl (by omega : q+j*n < 2^w)
  rw [show 7*n+9 = 1+(1+(1+(1+(1+(1+(1+(n*7+2)))))) ) by omega]
  exact ⟨t,(exec_word (by omega : q < 2^w)).seq <| (exec_word one).seq <|
    (exec_word size).seq <| (exec_word (by omega : p < 2^w)).seq <| mul.seq <| add.seq run,
    out,(keep 8 (by decide)).trans idx,rest⟩

def scatter : Code real 9 :=
  .seq (loadAt 5 6 0 3) <| .seq (.op (.alu .wordMul 6 ![3,7])) <|
  .seq (storeAt 5 6 4 6) (.op (.alu .wordAdd 3 ![3,1]))

def writeColumn (q p m n : ℕ) : Code real 9 :=
  .seq (.op (.const 0 (.word q))) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.const 2 (.word m))) <| .seq (.op (.const 3 (.word 0))) <|
  .seq (.op (.const 4 (.word p))) <| .seq (.op (.const 7 (.word n))) <|
  .seq (.op (.alu .wordAdd 4 ![4,8])) (.loop (belowLength 3 2) scatter)

theorem writeColumn_spec {x : Vec m} (idx : s.regs 8 = .inl j) (col : j < n)
    (one : 1 < 2^w) (fit : p+n < 2^w) (hp : p+m*n < 2^w) (hq : q+m ≤ p)
    (data : ∀ i, s.mem (q+i.val) = .inr (x i)) :
    ∃ t, Exec w (writeColumn q p m n) s t (8*m+9) ∧
      (∀ i, t.mem (p+i.val*n+j) = .inr (x i)) ∧ t.regs 8 = .inl j ∧
      ∀ a, (∀ i : Fin m, a ≠ p+i.val*n+j) → t.mem a = s.mem a := by
  let d := (((((s.set 0 (.inl q)).set 1 (.inl 1)).set 2 (.inl m)).set 3 (.inl 0)).set 4
    (.inl p)).set 7 (.inl n)
  let I (l : ℕ) (u : Data real 9) := u.regs 0 = .inl q ∧ u.regs 1 = .inl 1 ∧
    u.regs 2 = .inl m ∧ u.regs 3 = .inl l ∧ u.regs 4 = .inl (p+j) ∧ u.regs 7 = .inl n ∧
    u.regs 8 = .inl j ∧ (∀ i : Fin m, i.val < l → u.mem (p+i.val*n+j) = .inr (x i)) ∧
    ∀ a, (∀ i : Fin m, a ≠ p+i.val*n+j) → u.mem a = s.mem a
  have init : I 0 (d.set 4 (.inl (p+j))) :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,idx,by simp,fun _ _ => rfl⟩
  have len : m < 2^w := by omega
  obtain ⟨t,go,_,_,_,_,_,_,key,out,fr⟩ := scanExact (body := scatter) (b := 6) 3 2 len I
    (fun _ _ h => ⟨h.2.2.2.1,h.2.2.1⟩) init (by
      rintro i u ⟨src,inc,num,cur,dest,width,key,vec,fr⟩ hi
      have cell := (fr (q+i) (by intro; omega)).trans (data ⟨i,hi⟩)
      have lim := Nat.mul_le_mul_right n hi
      rw [Nat.succ_mul] at lim
      have read := exec_loadFieldAt (dst := 5) (tmp := 6) src cur (by omega : q+i < 2^w) cell
      let e := (u.set 6 (.inl (q+i))).set 5 (.inr (x ⟨i,hi⟩))
      have mul := exec_wordMul (s := e) (a := 3) (b := 7) (dst := 6) cur width
        (by omega : i < 2^w) (by omega) (by omega)
      have put := exec_storeFieldAt (s := e.set 6 (.inl (i*n))) (base := 4) (index := 6)
        (src := 5) (tmp := 6) (i := i*n) (x := x ⟨i,hi⟩) dest rfl
        (by omega : p+j+i*n < 2^w) (by decide) rfl
      let f := ((e.set 6 (.inl (i*n))).set 6 (.inl (p+j+i*n))).write (p+j+i*n) (.inr (x ⟨i,hi⟩))
      have next := exec_wordAdd (x := f) (a := 3) (b := 1) (dst := 3) cur inc (by omega : i+1 < 2^w)
      refine ⟨_,read.seq (mul.seq (put.seq next)),src,inc,num,rfl,dest,width,key,?_,?_⟩
      · rintro ⟨l,hl⟩ lt
        change l < i+1 at lt
        rcases Nat.lt_succ_iff_lt_or_eq.mp lt with h|rfl
        · have gap := Nat.mul_lt_mul_of_pos_right h (by omega : 0 < n)
          exact (Function.update_of_ne (by omega : p+l*n+j ≠ p+j+i*n) _ _).trans (vec ⟨l,hl⟩ h)
        rw [show p+(Fin.mk l hl).val*n+j = p+j+l*n by simp; omega]
        exact Function.update_self ..
      intro a ha
      have neq : a ≠ p+i*n+j := ha ⟨i,hi⟩
      exact (Function.update_of_ne (by omega : a ≠ p+j+i*n) _ _).trans (fr a ha))
  have add := exec_wordAdd (x := d) (a := 4) (b := 8) (dst := 4) rfl idx (by omega : p+j < 2^w)
  rw [show 8*m+9 = 1+(1+(1+(1+(1+(1+(1+(m*(6+2)+2))))))) by omega]
  exact ⟨t,(exec_word (by omega : q < 2^w)).seq <| (exec_word one).seq <|
    (exec_word len).seq <| (exec_word (Nat.two_pow_pos w)).seq <|
    (exec_word (by omega : p < 2^w)).seq <| (exec_word (by omega : n < 2^w)).seq <|
    add.seq go,fun i => out i i.isLt,key,fr⟩

end MatrixAlgorithms.Dense

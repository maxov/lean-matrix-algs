import Algorithms.Matrix.Order.Middle

/-! Row medians reuse one tournament tree. A run over m rows uses scratch
proportional to the row length, in addition to the m returned values. -/
namespace MatrixAlgorithms.Tournament
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n m p q w r : ℕ} {s t : D} {A : Dense.Mat m n}

def medians (A : Dense.Mat m n) : Vec m := fun i => middle (List.ofFn (A i))

structure Cursor (p r m n i : ℕ) (s : D) : Prop extends Bounds s n where
  zero : s.regs 0 = .inl 0
  scratch : s.regs 4 = .inl (r+m)
  row : s.regs 7 = .inl (p+n*i)
  out : s.regs 17 = .inl r
  index : s.regs 18 = .inl i
  count : s.regs 19 = .inl m

def advance : Block := .seq median <| .seq (storeAt 8 10 17 18) <|
  .seq (.op (.alu .wordAdd 7 ![7,2])) (.op (.alu .wordAdd 18 ![18,1]))

theorem advance_spec {i : Fin m} (h : Cursor p r m n i.val s)
    (data : Holds s p (Dense.flat A)) (sep : p+m*n ≤ r)
    (fit : r+m+4*n+1 < 2^w) (wide : 2 < 2^w) :
    ∃ t, ExecWithin w advance s t (sortTime n+6+(2+(1+1))) ∧ Cursor p r m n (i.val+1) t ∧
      t.mem (r+i.val) = .inr (medians A i) ∧
      (∀ j, j < r+i.val → t.mem j = s.mem j) := by
  have low : p+n*i.val+n ≤ r := by
    rw [add_assoc,← Nat.mul_succ]
    exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ i.isLt) _).trans
      (by rwa [Nat.mul_comm n m])
  have row : Holds s (p+n*i.val) (A i) := by
    intro j
    rw [show p+n*i.val+j.val = p+(j.val+n*i.val) by omega]
    exact Dense.cell data i j
  obtain ⟨d,run,val,keep,mem⟩ := median_spec
    ⟨h.toBounds,h.zero,h.scratch,h.row,by omega,fit,wide⟩ row
  have write := exec_storeFieldAt (tmp := 10) ((keep 17 (by decide)).trans h.out)
    ((keep 18 (by decide)).trans h.index) (by omega : r+i.val < 2^w) (by decide) val
  let y := (d.set 10 (.inl (r+i.val))).write (r+i.val) (.inr (medians A i))
  have next := exec_wordAdd (x := y) (dst := 7) (a := 7) (b := 2)
    (u := p+n*i.val) (v := n) ((keep 7 (by decide)).trans h.row)
    ((keep 2 (by decide)).trans h.len) (by omega : p+n*i.val+n < 2^w)
  have inc := exec_wordAdd (x := y.set 7 (.inl (p+n*i.val+n))) (dst := 18) (a := 18) (b := 1)
    (u := i.val) (v := 1) ((keep 18 (by decide)).trans h.index)
    ((keep 1 (by decide)).trans h.one) (by omega : i.val+1 < 2^w)
  refine ⟨_,run.seq (write.seq (next.seq inc)).within,
    ⟨⟨(keep 1 (by decide)).trans h.one,(keep 2 (by decide)).trans h.len⟩,
      (keep 0 (by decide)).trans h.zero,(keep 4 (by decide)).trans h.scratch,
      by rw [Nat.mul_succ,← add_assoc]; rfl,(keep 17 (by decide)).trans h.out,
      rfl,(keep 19 (by decide)).trans h.count⟩,Function.update_self ..,?_⟩
  exact fun j hj => (Function.update_of_ne hj.ne _ _).trans (mem _ (.inl (by omega)))

def loop : Block := .loop (belowLength 18 19) advance

theorem loop_spec (h : Cursor p r m n 0 s) (data : Holds s p (Dense.flat A))
    (sep : p+m*n ≤ r) (fit : r+m+4*n+1 < 2^w) (wide : 2 < 2^w) :
    ∃ t, ExecWithin w loop s t (m*(sortTime n+12)+2) ∧ Holds t r (medians A) ∧
      Cursor p r m n m t ∧ (∀ j, j < r → t.mem j = s.mem j) := by
  let I (i : ℕ) (d : D) := Cursor p r m n i d ∧
    (∀ j : Fin m, j.val < i → d.mem (r+j.val) = .inr (medians A j)) ∧
    (∀ k, k < r → d.mem k = s.mem k)
  have step (i d) (hd : I i d) (hi : i < m) :
      ∃ t, ExecWithin w advance d t (sortTime n+6+(2+(1+1))) ∧ I (i+1) t := by
    have input : Holds d p (Dense.flat A) := fun k => (hd.2.2 _ (by omega)).trans (data k)
    obtain ⟨t,run,cur,val,rest⟩ := advance_spec (i := ⟨i,hi⟩) hd.1 input sep fit wide
    change ∀ j, j < r+i → t.mem j = d.mem j at rest
    refine ⟨_,run,cur,?_,fun k hk => (rest _ (by omega)).trans (hd.2.2 k hk)⟩
    intro j hj
    by_cases eq : j.val = i
    · rw [show j = ⟨i,hi⟩ from Fin.ext eq]; exact val
    exact (rest _ (by omega)).trans (hd.2.1 j (by omega))
  obtain ⟨t,run,cur,out,mem⟩ := scan 18 19 (by omega : m < 2^w) I
    (fun _ _ z => ⟨z.1.index,z.1.count⟩) ⟨h,fun _ h₀ => (Nat.not_lt_zero _ h₀).elim,
      fun _ _ => rfl⟩ step
  exact ⟨_,run,fun j => out j j.isLt,cur,mem⟩

end
end MatrixAlgorithms.Tournament

import GraphAlgorithms.Sampled.Online.Setup.Copies

/-! Compute the digit width and cardinality, without materializing
the real confidence power or a tape of random samples. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section

variable {n m w : ℕ} {G : Graph n m} {b : Vec n} {δ η ε : ℝ} {s : D}

def bitCode : Block :=
  .seq (.op (.const 22 (.word 10))) <| .seq (.op (.alu .wordAdd 22 ![22,16])) <|
  .seq (.op (.const 23 (.word 3))) <| .seq (.op (.alu .wordMul 23 ![23,20]))
    (.op (.alu .wordAdd 22 ![22,23]))

theorem bit_spec (room : Room n m w δ η ε)
    (k : s.regs 16 = .inl (exponent n δ))
    (l : s.regs 20 = .inl (Nat.clog 2 ((m+n)*copies n δ η+1))) :
    ∃ t, Exec w bitCode s t 5 ∧ t.regs 22 = .inl (bits n m δ η) ∧ Frame {22,23} ∅ s t := by
  let L := Nat.clog 2 ((m+n)*copies n δ η+1)
  have fit := Nat.lt_two_pow_self.trans room.radix
  change 10+exponent n δ+3*L < 2^w at fit
  refine ⟨_,thenDo 4 (exec_word (by omega : 10 < 2^w)) <|
    thenDo 3 (exec_wordAdd (u := 10) (v := exponent n δ) rfl (by exact k) (by omega)) <|
    thenDo 2 (exec_word (by omega : 3 < 2^w)) <|
    thenDo 1 (exec_wordMul (i := 3) (j := L) rfl (by exact l) (by omega) (by omega) (by omega))
      (exec_wordAdd (u := 10+exponent n δ) (v := 3*L) rfl rfl fit),rfl,⟨?_,fun _ _ => rfl⟩⟩
  intro i hi
  simp at hi
  simp [Data.set,hi.1,hi.2]

def splitCode : Block :=
  .seq (clog2 3 1 14 15) (.seq levelCode capacityCode)

def digitCode : Block :=
  .seq (clog2 19 1 20 21) (.seq bitCode (power2 22 1 21 23))

def digitTime (n m : ℕ) (δ η : ℝ) :=
  4*Nat.clog 2 ((m+n)*copies n δ η+1)+4+(5+(4*bits n m δ η+4))

structure Settings (n m : ℕ) (δ η ε : ℝ) (s : D) : Prop where
  zero : s.regs 0 = .inl 0
  ptr : s.regs 4 = .inl (offset n m)
  next : s.regs 5 = .inl (offset n m+1)
  last : s.regs 6 = .inl (offset n m+1+1)
  p : s.regs 13 = .inl (precision ε)
  r : s.regs 18 = .inl (copies n δ η)
  width : s.regs 22 = .inl (bits n m δ η)
  size : s.regs 23 = .inl (2^bits n m δ η)

theorem Header.keep {t : D} {R : Set Reg} {W : Set ℕ}
    (h : Header n m s) (f : Frame R W s t) (out : ∀ i : Reg, i.val ≤ 6 → i ∉ R) :
    Header n m t :=
  ⟨(f.reg _ (out _ (by decide))).trans h.zero,(f.reg _ (out _ (by decide))).trans h.one,
   (f.reg _ (out _ (by decide))).trans h.edges,(f.reg _ (out _ (by decide))).trans h.vertices,
   (f.reg _ (out _ (by decide))).trans h.ptr,(f.reg _ (out _ (by decide))).trans h.next,
   (f.reg _ (out _ (by decide))).trans h.last⟩

theorem compute_spec (h : Header n m s) (cnt : Counts δ η ε s)
    (room : Room n m w δ η ε) (hn : 1 < n) (he : 0 < η) :
    ∃ t, Exec w (.seq splitCode digitCode) s t
      (4*Nat.clog 2 n+4+(5+8)+digitTime n m δ η) ∧ Settings n m δ η ε t ∧ t.mem = s.mem := by
  obtain ⟨u,log,l,_,f⟩ := clog2_spec 14 15 h.vertices h.one (room.graph he)
    (by decide) (by decide) (by decide)
  obtain ⟨y,lev,k,levels',g⟩ := level_spec room he ((f.reg 1 (by decide)).trans h.one)
    ((f.reg 11 (by decide)).trans cnt.a) l
  have hy := h.keep (f.union g) (by decide)
  obtain ⟨z,cap,r,M,i⟩ := capacity_spec room hn he hy (((f.union g).reg _ (by decide)).trans cnt.c) levels'
  have hz := hy.keep i (by decide)
  have fit : 2^Nat.clog 2 ((m+n)*copies n δ η+1) < 2^w := by
    apply lt_of_le_of_lt _ room.radix
    apply Nat.pow_le_pow_right (by decide)
    unfold bits digits
    omega
  obtain ⟨v,log',mval,_,j⟩ := clog2_spec 20 21 M hz.one fit (by decide) (by decide) (by decide)
  obtain ⟨a,num,bval,o⟩ := bit_spec room (((i.union j).reg _ (by decide)).trans k) mval
  obtain ⟨t,pow,_,size,q⟩ := power2_spec 21 23 bval (((j.union o).reg _ (by decide)).trans hz.one)
    room.radix (by decide) (by decide) (by decide)
  have last := (j.union o).union q
  have ht := hz.keep last (by decide)
  have all := ((f.union g).union i).union last
  exact ⟨_,(log.seq (lev.seq cap)).seq (log'.seq (num.seq pow)),⟨ht.zero,ht.ptr,ht.next,ht.last,
    (all.reg _ (by decide)).trans cnt.p,(last.reg _ (by decide)).trans r,
    (q.reg _ (by decide)).trans bval,size⟩,funext fun j => all.mem j (by simp)⟩

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup

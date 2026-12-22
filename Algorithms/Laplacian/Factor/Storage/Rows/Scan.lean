import Algorithms.Laplacian.Factor.Storage.Rows.Visit

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
variable {N B p q r c w : ℕ} {s t : D} {H : Bag N} {k : Fin N}
    {dead : Finset (Fin N)}

def readRow : Block :=
  .seq (loadAt 4 4 20 18) <| .seq (.op (.const 2 (.word 0))) <|
  .seq (.op (.const 7 (.rational 0))) <| .seq (.op (.const 3 (.word 0))) <|
  .loop (belowLength 3 4) (.seq visit (.op (.alu .wordAdd 3 ![3,1])))

abbrev Fixed (i : Reg) := Safe i ∧ i ≠ 3 ∧ i ≠ 4

theorem Reader.keep (h : Reader N B p q r c k s)
    (same : ∀ i, Fixed i → t.regs i = s.regs i) : Reader N B p q r c k t := by
  obtain ⟨⟨one,len,lab,wt,n⟩,zero,l,v,m,z⟩ := h
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;> rw [same] <;> first | assumption | decide

/-- Only the live star needs contiguous space. The loop still pays for the
entire historical incidence row, including all stale entries. -/
theorem readRow_spec (h : Reader N B p q r c k s) (rows : Rows B p H s)
    (flags : Marked dead q s) (fresh : k ∉ dead) (cap : H.length ≤ B)
    (sep : stop p N B ≤ r) (low : q+N ≤ r)
    (space : r+degree (live dead H) k ≤ c) (fit : c+degree (live dead H) k < 2^w) :
    ∃ t, ExecWithin w readRow s t (7+19*degree H k) ∧ Buffer k r c (star (live dead H) k) t ∧
      (∀ i, Fixed i → t.regs i = s.regs i) ∧ Outside s t r (c+degree (live dead H) k-r) := by
  let L := star H k
  let size := degree (live dead H) k
  let seen (i : ℕ) := (L.take i).filter (eligible dead k)
  have full : L.filter (eligible dead k) = star (live dead H) k := gather dead H k fresh
  have limit (i : ℕ) : (seen i).length ≤ size := by
    have eq : seen i ++ (L.drop i).filter (eligible dead k) = star (live dead H) k := by
      unfold seen
      rw [← List.filter_append,List.take_append_drop,full]
    have bound := congrArg List.length eq
    rw [List.length_append] at bound
    change _ ≤ (star (live dead H) k).length
    omega
  have count : L.length ≤ B := (count_le H k).trans cap
  have off : stop p N B = p+N+N*B+N*B := rfl
  have mul : B ≤ N*B := Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt k.isLt)
  have bound : L.length < 2^w := by omega
  let I (i : ℕ) (d : D) := Reader N B p q r c k d ∧ Buffer k r c (seen i) d ∧
    d.regs 3 = .inl i ∧ d.regs 4 = .inl L.length ∧ (∀ j, Fixed j → d.regs j = s.regs j) ∧
    Outside s d r (c+size-r)
  let a := (((((s.set 4 (.inl (p+k.val))).set 4 (.inl L.length)).set 2 (.inl 0)).set 7
    (.inr 0)).set 3 (.inl 0))
  have init : I 0 a := by
    have keep (j : Reg) (hj : Fixed j) : a.regs j = s.regs j := by
      have fact : ∀ j : Reg, Fixed j → j ≠ 2 ∧ j ≠ 7 := by decide
      obtain ⟨n₂,n₇⟩ := fact j hj
      simp [a,Data.set,n₂,n₇,hj.2.1,hj.2.2]
    refine ⟨h.keep keep,?_,rfl,rfl,keep,fun _ _ => rfl⟩
    simp only [seen,List.take_zero,List.filter_nil]
    exact ⟨rfl,by rw [List.map_nil,List.sum_nil]; rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  let body : Block := .seq visit (.op (.alu .wordAdd 3 ![3,1]))
  have step (i d) (z : I i d) (hi : i < L.length) :
      ∃ t, ExecWithin w body d t 17 ∧ I (i+1) t := by
    obtain ⟨hd,buf,idx,len,saved,mem⟩ := z
    have eq : seen (i+1) = seen i ++ [L[i]].filter (eligible dead k) := by
      unfold seen
      rw [List.take_succ_eq_append_getElem hi,List.filter_append]
    have le := limit (i+1)
    rw [eq] at le
    have f : Marked dead q d := fun j => (mem _ (by omega)).trans (flags j)
    obtain ⟨endPt,wt⟩ := (rows k).cells i hi
    have pos := below k (hi.trans_le count)
    have x : ids p N+addr k i < r := by unfold ids; omega
    have y : values p N B+addr k i < r := by unfold values ids; omega
    obtain ⟨u,call,out,keep,rest⟩ := visit_spec (e := L[i]) hd f idx (hi.trans_le count)
      ((mem _ (.inl x)).trans endPt) ((mem _ (.inl y)).trans wt) buf sep low
      (by omega : r < 2^w) (by
        intro ok
        simp [ok] at le
        constructor <;> omega)
    have inc := exec_wordAdd (dst := 3) ((keep 3 (by decide)).trans idx)
      ((keep 1 (by decide)).trans hd.one) (by omega : i+1 < 2^w)
    have same (j : Reg) (hj : Fixed j) : (u.set 3 (.inl (i+1))).regs j = s.regs j :=
      (Function.update_of_ne hj.2.1 _ _).trans ((keep _ hj.1).trans (saved _ hj))
    refine ⟨_,call.seq inc.within,h.keep same,?_,rfl,(keep 4 (by decide)).trans len,
      same,fun j hj => (rest _ (by omega)).trans (mem j hj)⟩
    rw [eq]
    exact ⟨out.len,out.total,out.cells⟩
  obtain ⟨t,loop,_,out,_,_,keep,mem⟩ := scan 3 4 bound I
    (fun _ _ z => ⟨z.2.2.1,z.2.2.2.1⟩) init step
  have eq : seen L.length = star (live dead H) k := by
    simpa [seen] using full
  rw [eq] at out
  have num := exec_loadWordAt (dst := 4) (tmp := 4) h.lengths h.pivot
    (by omega : p+k.val < 2^w) bound (rows k).len
  rw [show 7+19*degree H k = 2+(1+(1+(1+(L.length*(17+2)+2)))) by change 7+19*L.length = _; omega]
  exact ⟨_,num.within.seq ((exec_word (Nat.two_pow_pos w)).within.seq
    (exec_zero.within.seq ((exec_word (Nat.two_pow_pos w)).within.seq loop))),out,keep,mem⟩

end
end GraphAlgorithms.Elim.Incidence.Machine

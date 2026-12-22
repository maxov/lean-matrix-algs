import Algorithms.Graph.FairFlow.HeaderCounts

/-! Write a solver header in the saved-register area. The cursor
then points to the base of virtual memory. Register 6 holds the stride. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.LevelOrder
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Balance
variable {n m k w p : ℕ} {s : Data real 11}

variable {T L M : ℕ} {δ c : ℚ}

def writeHeader (T L M : ℕ) (δ c : ℚ) : Code real 11 :=
  .seq counts (.seq (clog2 9 1 7 10) (writer.write (template T L M δ c)))

theorem writeHeader_spec (h : Counts s n m k) (pos : 0 < n) (len : 0 < k)
    (room : p+Segment.space (pitch n m k) ≤ 2^w) (start : s.regs 8 = .inl (p+24))
    (ok : Record.Valid w (header n m k T L M δ c)) :
    ∃ t, ExecWithin w (writeHeader T L M δ c) s t (4*orderDepth (k*n*2)+2188) ∧
      OutputsSlice t.mem (p+24) (header n m k T L M δ c) ∧
      t.regs 6 = .inl (pitch n m k) ∧ t.regs 8 = .inl (p+88) ∧
      (∀ j : Fin 11, j.val < 5 → t.regs j = s.regs j) ∧
      ∀ j, j < p+24 ∨ p+88 ≤ j → t.mem j = s.mem j := by
  have bound := Segment.fit (pitch n m k)
  rw [Segment.space] at room
  have space : 64+32*pitch n m k < 2^w := by omega
  have nonzero : 0 < k*n*2 := by positivity
  have depth : Nat.clog 2 (k*n*2+1) = orderDepth (k*n*2) := by
    rw [orderDepth,log2_succ_eq_clog,max_eq_left (by omega)]
  have power : 2^Nat.clog 2 (k*n*2+1) < 2^w := by
    rw [depth,orderDepth,pow_succ]
    have := Nat.log2_self_le nonzero.ne'
    unfold pitch stride records at space
    omega
  obtain ⟨d,prepare,arg,src,keep⟩ := counts_spec h pos len space
  have one := (keep.reg 1 (by decide)).trans h.one
  obtain ⟨u,log,bits,_,rest⟩ := clog2_spec 7 10 arg one power (by decide) (by decide) (by decide)
  rw [depth] at bits log
  have input (i) : u.regs (writer.src i) = .inl (parameters n m k i) := by
    by_cases e : i = Parameter.bits
    · subst i; exact bits
    exact (rest.reg _ (by cases i <;> first | decide | exact (e rfl).elim)).trans (src i e)
  have ptr := rest.reg 8 (by decide)
  have length : (template T L M δ c).length = 64 := List.length_ofFn
  rw [← template_eq] at ok
  obtain ⟨t,go,regs,cur,data,frame⟩ := Record.Template.write_spec (template T L M δ c)
    (u := writer) (p := p+24) (s := u) (ptr.trans ((keep.reg _ (by decide)).trans start))
    ((rest.reg 1 (by decide)).trans one) input (layout_fit pos len space) ok (price T L M δ c)
    (by rw [length]; omega)
  rw [template_eq] at data
  rw [length] at cur frame go
  rw [rest.mem_eq,keep.mem_eq] at frame
  refine ⟨t,(prepare.within.seq (log.within.seq go)).mono (by omega),data,
    (regs 6 (by decide)).trans (input .pageSize),cur,?_,frame⟩
  intro j hj
  exact (regs j (by simp [writer]; omega)).trans
    ((rest.reg j (by simp; omega)).trans (keep.reg j (by simp; omega)))

end GraphAlgorithms.Congestion.Network.LevelOrder

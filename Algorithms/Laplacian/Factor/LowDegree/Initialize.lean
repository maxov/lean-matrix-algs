import Algorithms.Laplacian.Factor.LowDegree.Ledger

/-! Compute the initial degree sum from row lengths and clear each
stale counter in the same pass. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section
variable {N M w n q : ℕ} {x : Arena N M} {s t : D}

def initRow : Block :=
  .seq (loadAt 8 8 20 3) <| .seq (.op (.alu .wordAdd 12 ![12,8])) <|
  .seq (storeAt 0 11 14 3) (.op (.alu .wordAdd 3 ![3,1]))

def initCounts := sweep 23 (.op (.const 12 (.word 0))) initRow

theorem initCounts_spec {V : Finset (Fin N)} {a : Store N}
    (h : Header x s) (off : base x+N+2 = x.pool) (fit : x.high < 2^w)
    (rows : Rows (N*M) x.rows a.edges s) (closed : Low.Closed V a) (size : a.edges.length ≤ M) :
    ∃ t, ExecWithin w initCounts s t (11+8*N) ∧ Counters x V a a.edges t ∧
      (∀ j, Safe j → t.regs j = s.regs j) ∧ Outside s t (base x) (N+1) := by
  have eq := x.layout
  let v (b : ℕ) := ∑ j : Fin N, if j.val < b then degree a.edges j else 0
  let P (b : ℕ) (y : D) := ∀ j : Fin N, j.val < b → y.mem (base x+j.val) = .inl 0
  have endVal : v N = Low.total a.edges := by simp [v,Low.total]
  have bound (b) : v b < 2^w := by
    have le : v b ≤ Low.total a.edges := Finset.sum_le_sum fun _ _ => by split <;> omega
    have tot : Low.total a.edges ≤ 2*a.edges.length := handshake _ _
    omega
  suffices ∃ t, ExecWithin w initCounts s t (5+(1+(1+(N*(6+2)+2+2)))) ∧
      t.mem (base x+N) = .inl (v N) ∧ (∀ j, Safe j → t.regs j = s.regs j) ∧
      Outside s t (base x) (N+1) ∧
      ∃ y, P N y ∧ ∀ i : Fin N, t.mem (base x+i.val) = y.mem (base x+i.val) by
    obtain ⟨z,run,value,keep,out,y,p,mem⟩ := this
    rw [endVal] at value
    exact ⟨_,run.mono (by omega),⟨closed,value,fun i _ =>
      ⟨0,(mem i).trans (p i i.isLt),rfl⟩⟩,keep,out⟩
  apply sweep_spec (b := 6) h off fit (by decide) h.dim (by omega) v P (bound _)
  · intro y loc ptr
    have init := exec_word (s := y) (dst := 12) (Nat.two_pow_pos w)
    have f := Frame.scratch loc.within {14} (by decide)
    exact ⟨_,init,⟨ptr,by simp only [show v 0 = 0 by simp [v]]; rfl,rfl,
      fun i hi => by
        obtain ⟨h₁,h₂,h₃⟩ := (show ∀ j : Reg, Safe j → j ≠ 3 ∧ j ≠ 12 ∧ j ∉ ({14} : Set Reg) by decide) i hi
        simp only [Data.set,Function.update_of_ne h₁,Function.update_of_ne h₂]
        exact f.reg i h₃,fun _ _ => congrFun f.mem_eq _⟩,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  intro i y cur ok hi
  let j : Fin N := ⟨i,hi⟩
  have add : v (i+1) = v i + degree a.edges j := by
    have step (k : Fin N) : (if k.val < i+1 then degree a.edges k else 0) =
        (if k.val < i then degree a.edges k else 0) + if k = j then degree a.edges k else 0 := by
      by_cases e : k = j
      · subst k; simp [j]
      rw [ite_eq_right e,add_zero]; have : k.val ≠ i := fun he => e (Fin.ext he)
      split_ifs <;> first | rfl | omega
    simp only [v,step,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have cap := bound (i+1)
  rw [add] at cap
  have get := exec_loadWordAt (dst := 8) (tmp := 8) ((cur.keep 20 (by decide)).trans h.lengths)
    cur.idx (by omega : x.rows+i < 2^w) (by omega : degree a.edges j < 2^w)
    ((cur.mem _ (by omega)).trans (rows j).len)
  let z := (((y.set 8 (.inl (x.rows+i))).set 8 (.inl (degree a.edges j))).set 12
    (.inl (v i+degree a.edges j)))
  have set := exec_storeWordAt (s := z) (src := 0) (tmp := 11) (base := 14) (index := 3)
    (a := base x) (i := i) (j := 0) cur.ptr cur.idx (by omega : base x+i < 2^w) (by decide)
    ((cur.keep 0 (by decide)).trans h.zero) (Nat.two_pow_pos _)
  let d := (z.set 11 (.inl (base x+i))).write (base x+i) (.inl 0)
  have inc := exec_wordAdd (x := d) (a := 3) (b := 1) (dst := 3) (u := i) (v := 1)
    cur.idx ((cur.keep 1 (by decide)).trans h.one) (by omega : i+1 < 2^w)
  have run : Exec w initRow y (d.set 3 (.inl (i+1))) 6 := get.seq <|
    thenDo 3 (exec_wordAdd (by exact cur.acc) rfl cap) (set.seq inc)
  refine ⟨_,run.within,⟨cur.ptr,by rw [add]; rfl,rfl,
    fun k hk => (saved run.within (by decide) k hk).trans (cur.keep k hk),?_⟩,?_⟩
  · intro a ha
    exact (Function.update_of_ne (by omega : a ≠ base x+i) _ _).trans (cur.mem a ha)
  intro k hk
  by_cases e : k.val = i
  · rw [e]; exact Function.update_self ..
  exact (Function.update_of_ne (by omega : base x+k.val ≠ base x+i) _ _).trans (ok k (by omega))

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot

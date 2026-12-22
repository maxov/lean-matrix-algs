import Algorithms.Laplacian.Factor.LowDegree.Adjust

/-! The scan invariant records the number of deleted incidences per
vertex and the change in total degree due to loops. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section
variable {N M w d n p q : ℕ} {x : Arena N M} {s t : D}
    {V : Finset (Fin N)} {a : Store N} {L : Bag N} {k : Fin N}

theorem update_spec (h : Header x s) (off : base x+N+2 = x.pool) (fit : x.high < 2^w)
    (ledger : Counters x V a L s) (size : a.edges.length ≤ M) (cap : L.length+M ≤ N*M)
    (z : Tape (degree a.edges k)) (len : s.regs 2 = .inl (degree a.edges k))
    (ptr : s.regs 16 = .inl x.ends) (ends : Indices s x.ends (endpoint a.edges k))
    (l : s.regs 6 = .inl p) (r : s.regs 4 = .inl q) (lo : x.pool ≤ p) (lo' : x.pool ≤ q)
    (hi : p+degree a.edges k < 2^w) (hi' : q+degree a.edges k < 2^w)
    (left : Indices s p fun i => (draw a.edges k (z i)).a)
    (right : Indices s q fun i => (draw a.edges k (z i)).b) :
    ∃ t, ExecWithin w adjust s t (12+18*degree a.edges k) ∧
      Counters x (V.erase k) (a.step k z) (L ++ batch a.edges k z) t ∧
      (∀ j, Safe j → t.regs j = s.regs j) ∧ Outside s t (base x) (N+1) := by
  have eq := x.layout
  let d := degree a.edges k
  let f := endpoint a.edges k
  let u := fun i => (draw a.edges k (z i)).a
  let v := fun i => (draw a.edges k (z i)).b
  let acc (i : ℕ) := Low.total a.edges - Low.loops u v i
  let stale (i : ℕ) (j : Fin N) := degree L j - degree a.edges j + Low.count f j i
  let P (i : ℕ) (y : D) := ∀ j ∈ V, y.mem (base x+j.val) = .inl (stale i j)
  have small : d ≤ M := fits k size
  have total : Low.total a.edges ≤ 2*a.edges.length := handshake _ _
  have dec : Low.total (a.step k z).edges + Low.loops u v d = Low.total a.edges :=
    Low.decrease _ _ _
  have last : acc d = Low.total (a.step k z).edges := by unfold acc; omega
  have start : acc 0 = Low.total a.edges := by simp [acc,Low.loops]
  have bound (i) : acc i < 2^w := by unfold acc; omega
  suffices ∃ t, ExecWithin w adjust s t (5+(2+(1+(d*(16+2)+2+2)))) ∧
      t.mem (base x+N) = .inl (acc d) ∧ (∀ j, Safe j → t.regs j = s.regs j) ∧
      Outside s t (base x) (N+1) ∧
      ∃ y, P d y ∧ ∀ i : Fin N, t.mem (base x+i.val) = y.mem (base x+i.val) by
    obtain ⟨y,run,value,keep,out,t,post,mem⟩ := this
    rw [last] at value
    refine ⟨_,run.mono (by unfold d; omega),⟨ledger.closed.next z,value,?_⟩,keep,out⟩
    intro i hmem
    obtain ⟨ne,mem'⟩ := Finset.mem_erase.mp hmem
    refine ⟨_,(mem i).trans (post i mem'),?_⟩
    obtain ⟨_,_,len'⟩ := ledger.row i mem'
    have split := Low.part a.edges k i
    rw [Low.removed _ _ _ ne] at split
    change _ = degree (rest a.edges k ++ batch a.edges k z) i + _
    rw [Low.degree_add,Low.degree_add]
    unfold stale d f
    omega
  apply sweep_spec (b := 16) h off fit (by decide) len (by omega) acc P (bound _)
  · intro y loc b
    have g := Frame.scratch loc.within {14} (by decide)
    have get := exec_loadWordAt (tmp := 12) (dst := 12) b ((g.reg 23 (by decide)).trans h.dim)
      (by omega : base x+N < 2^w) (by omega : Low.total a.edges < 2^w)
      ((congrFun g.mem_eq _).trans ledger.value)
    refine ⟨_,get,⟨b,by rw [start]; rfl,rfl,?_,fun _ _ => congrFun g.mem_eq _⟩,?_⟩
    · intro i si
      obtain ⟨h₁,h₂,h₃⟩ := (show ∀ j : Reg, Safe j → j ≠ 3 ∧ j ≠ 12 ∧ j ∉ ({14} : Set Reg)
        by decide) i si
      simp only [Data.set,Function.update_of_ne h₁,Function.update_of_ne h₂]
      exact g.reg i h₃
    intro j hj
    obtain ⟨b',cell,de⟩ := ledger.row j hj
    rw [show stale 0 j = b' by simp [stale,Low.count,de]]
    exact (congrFun g.mem_eq _).trans cell
  intro i y cur ok lt
  let j : Fin d := ⟨i,lt⟩
  have step : Low.loops u v (i+1) = Low.loops u v i + if u j = v j then 2 else 0 :=
    loops_step _ _ j
  have lim := loops_le u v (i+1)
  have fitN : N < 2^w := by omega
  have first := exec_loadWordAt (tmp := 8) (dst := 8) ((cur.keep 6 (by decide)).trans l) cur.idx
    (by omega : p+i < 2^w) ((u j).isLt.trans fitN) ((cur.mem _ (by omega)).trans (left j))
  let y' := (y.set 8 (.inl (p+i))).set 8 (.inl (u j).val)
  have second := exec_loadWordAt (s := y') (tmp := 9) (dst := 9) (base := 4) (index := 3)
    (a := q) (i := i) ((cur.keep 4 (by decide)).trans r) cur.idx (by omega : q+i < 2^w)
    ((v j).isLt.trans fitN) ((cur.mem _ (by omega)).trans (right j))
  let y'' := (y'.set 9 (.inl (q+i))).set 9 (.inl (v j).val)
  obtain ⟨z',sub,res⟩ := deduct_spec (s := y'') (i := u j) (j := v j)
    ((cur.keep 1 (by decide)).trans h.one) cur.acc rfl rfl fitN (bound i)
    (Nat.le_sub_of_add_le ((Nat.add_comm _ _).le.trans (step.ge.trans (lim.trans ((Nat.le_add_left _ _).trans dec.le)))))
  have test : ExecWithin w measure y z' 8 := first.within.seq (second.within.seq sub)
  have g := Frame.scratch test {8,9,12} (by decide)
  have hv : f j ∈ V := by
    by_contra bad
    exact (endpoint_ok a.edges k j).2 _ (ledger.closed _ bad) rfl
  have bumpFit : stale i (f j)+1 < 2^w := by
    have le : Low.count f (f j) i ≤ d := (Finset.sum_le_sum
      (g := fun _ => 1) fun _ _ => by split <;> omega).trans_eq (by simp [d])
    have le' : degree L (f j) ≤ L.length := count_le L (f j)
    unfold stale
    omega
  obtain ⟨t,move,idx,mem⟩ := bump_spec ((g.reg 1 (by decide)).trans
    ((cur.keep 1 (by decide)).trans h.one)) ((g.reg 14 (by decide)).trans cur.ptr)
    ((g.reg 16 (by decide)).trans ((cur.keep 16 (by decide)).trans ptr))
    ((g.reg 3 (by decide)).trans cur.idx) ((congrFun g.mem_eq _).trans
      ((cur.mem _ (by omega)).trans (ends j))) ((congrFun g.mem_eq _).trans (ok (f j) hv))
    (by omega) (by omega) (by omega) bumpFit
  rw [g.mem_eq] at mem
  refine ⟨_,test.seq move.within,⟨(Frame.saved move.within 14 (by decide)).trans
    ((g.reg 14 (by decide)).trans cur.ptr),?_,idx,?_,?_⟩,?_⟩
  · rw [Frame.saved move.within 12 (by decide),res]
    unfold acc; rw [step,Nat.sub_sub]
  · intro r hr
    exact (saved move.within (by decide) r hr).trans
      ((g.reg r ((show ∀ j : Reg, Safe j → j ∉ ({8,9,12} : Set Reg) by decide) r hr)).trans (cur.keep r hr))
  · intro a ha
    rw [mem,Function.update_of_ne (by omega : a ≠ base x+(f j).val)]
    exact cur.mem _ ha
  intro b hb
  have upd : stale (i+1) b = stale i b + if f j = b then 1 else 0 := by
    unfold stale
    rw [show i = j.val from rfl,count_step,add_assoc]
  rw [mem,upd]
  by_cases e : f j = b
  · subst b; simp [f]
  rw [Function.update_of_ne (by omega : base x+b.val ≠ base x+(f j).val),ok b hb,ite_eq_right e,add_zero]

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot

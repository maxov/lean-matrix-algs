import Algorithms.Laplacian.Sampling.Quantile.Bucket.Phase

/-! Produce the same two arrays as the bisection kernel. Table space
is reused by the clique emitter after the last weighted draw. -/
namespace GraphAlgorithms.Quantile.Machine.Bucket
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
variable {N M w p q r : ℕ} {s : D} {a : Input} {b : Bool}

structure Source (N M w : ℕ) (a : Input) (p : ℕ) (s : D) : Prop extends Capacity N M w a.n s where
  zero : s.regs 0 = .inl 0
  dst : s.regs 4 = .inl p
  weights : ∃ q, s.regs 15 = .inl q ∧ q+a.n ≤ p ∧ Holds s q a.w
  first : ∃ q, s.regs 5 = .inl (q+offset N M) ∧ q+offset N M+a.n ≤ p ∧ Row N M a false q s
  second : ∃ q, s.regs 17 = .inl (q+offset N M) ∧ q+offset N M+a.n ≤ p ∧ Row N M a true q s

def send (b : Bool) : Block :=
  .seq (.op (.alu .wordAdd 4 ![4,2])) (.seq (Dense.putWord 2) (phase b))

private theorem send_spec (h : Capacity N M w a.n s) (zero : s.regs 0 = .inl 0)
    (ptr : s.regs 6 = .inl p) (keys : Holds s p (cdf a.w)) (table : Table a.w (base p a.n) s)
    (total : s.regs 7 = .inr (cum a.w a.n)) (src : s.regs 5 = .inl (q+offset N M))
    (row : Row N M a b q s) (dst : s.regs 4 = .inl r)
    (sep : q+offset N M+a.n ≤ p) (lo : p ≤ r) (hi : r+a.n+1+a.n ≤ base p a.n)
    (fit : p+4*a.n+3 < 2^w) :
    ∃ t, ExecWithin w (send b) s t (3+price a b) ∧
      t.regs 4 = .inl (r+a.n+1) ∧ t.mem (r+a.n) = .inl a.n ∧
      Indices t (r+a.n+1) (a.pick b) ∧ t.regs 7 = .inr (cum a.w a.n) ∧
      (∀ j, Live j → j ≠ 4 → t.regs j = s.regs j) ∧ Outside s t (r+a.n) (a.n+1) := by
  have room : base p a.n < 2^w := by unfold base; omega
  let y := s.set 4 (.inl (r+a.n))
  let z := (y.write (r+a.n) (.inl a.n)).set 4 (.inl (r+a.n+1))
  have add := exec_wordAdd (dst := 4) dst h.len (by omega : r+a.n < 2^w)
  have put := Dense.put_spec (s := y) (src := 2) (p := r+a.n) (v := a.n) rfl h.one h.len
    (by omega : a.n < 2^w) (by omega)
  have saved (i : ℕ) (hi : i ≠ r+a.n) : z.mem i = s.mem i := Function.update_of_ne hi _ _
  have hz : Capacity N M w a.n z :=
    ⟨⟨h.one,h.len⟩,h.dim,h.size,h.small,h.product,h.wide,h.rows⟩
  obtain ⟨t,run,out,sum,keep,mem⟩ := phase_spec (a := a) (b := b) (q := q)
    (r := r+a.n+1) hz zero ptr (fun j => (saved _ (by omega)).trans (keys j))
    (fun j hj => (saved _ (by omega)).trans (table j hj)) total src
    (row.keep (fun i h => saved _ (by omega))) rfl sep (by omega) hi fit
  rw [show 3+price a b = 1+(2+price a b) by omega]
  refine ⟨_,add.within.seq (put.within.seq run),keep 4 (by decide),?_,out,sum,?_,?_⟩
  · rw [mem _ (by omega)]
    simp [z,Data.set,Data.write]
  · intro j _ ne
    rw [keep j (by assumption)]
    simp [z,y,Data.set,Data.write,ne]
  intro i hi
  exact (mem _ (by omega)).trans (saved _ (by omega))

def position : Block :=
  .seq (.op (.copy 6 4)) <|
  .seq (.op (.alu .wordAdd 4 ![4,2])) <|
  .seq (.op (.alu .wordAdd 4 ![4,1])) <|
  .seq (.op (.alu .wordAdd 4 ![4,2])) <|
  .seq (.op (.alu .wordAdd 4 ![4,1])) (.op (.alu .wordAdd 4 ![4,2]))

def setup : Block :=
  .seq cumulative (.seq position (.seq tabulate (.op (.copy 4 6))))

theorem setup_spec {n : ℕ} {v : Vec n} (pos : ∀ i, 0 < v i)
    (h : Bounds s n) (out : s.regs 4 = .inl p)
    (weights : ∃ q, s.regs 15 = .inl q ∧ q+n ≤ p ∧ Holds s q v)
    (fit : p+4*n+3 < 2^w) :
    ∃ t, ExecWithin w setup s t (35*n+17) ∧ t.regs 6 = .inl p ∧ t.regs 4 = .inl p ∧
      Holds t p (cdf v) ∧ Table v (base p n) t ∧ t.regs 7 = .inr (cum v n) ∧
      (∀ j, Live j → j ≠ 6 → t.regs j = s.regs j) ∧ Outside s t p (4*n+3) := by
  obtain ⟨q,wp,le,data⟩ := weights
  obtain ⟨d,scan,cdfData,total,kd,md⟩ := cumulative_spec h out wp data le
    (by omega : p+n < 2^w)
  have cap : Bounds d n := ⟨(kd 1 (by decide)).trans h.one,(kd 2 (by decide)).trans h.len⟩
  have dst := (kd 4 (by decide)).trans out
  have moved : ∃ e, Exec w position d e 6 ∧ e.regs 4 = .inl (base p n) ∧
      e.regs 6 = .inl p := by
    exact ⟨_,thenDo 5 (exec_copy dst (by omega)) <|
      thenDo 4 (exec_wordAdd (u := p) (v := n) (by exact dst) (by exact cap.len) (by omega)) <|
      thenDo 3 (exec_wordAdd (u := p+n) (v := 1) rfl (by exact cap.one) (by omega)) <|
      thenDo 2 (exec_wordAdd (u := p+n+1) (v := n) rfl (by exact cap.len) (by omega)) <|
      thenDo 1 (exec_wordAdd (u := p+n+1+n) (v := 1) rfl (by exact cap.one) (by omega))
        (exec_wordAdd (u := p+n+1+n+1) (v := n) rfl (by exact cap.len) (by omega)),rfl,rfl⟩
  obtain ⟨e,run,tab,ptr⟩ := moved
  have f := Frame.scratch run.within {4,6} (by decide)
  have addr : base p n = p+3*n+2 := by unfold base; omega
  obtain ⟨g,build,table,sum,kg,mg⟩ := tabulate_spec (w := w) pos
    ⟨(f.reg 1 (by decide)).trans cap.one,(f.reg 2 (by decide)).trans cap.len⟩
    ptr (fun j => (congrFun f.mem_eq _).trans (cdfData j)) tab
    ((f.reg 7 (by decide)).trans total) (by omega) (by omega)
  have start := (kg 6 (by decide)).trans ptr
  have back := exec_copy (dst := 4) start (by omega : p < 2^w)
  rw [show 35*n+17 = 9*n+4+(6+(26*n+6+1)) by omega]
  refine ⟨_,scan.seq (run.within.seq (build.seq back.within)),start,rfl,
    fun j => (mg _ (by omega)).trans ((congrFun f.mem_eq _).trans (cdfData j)),table,sum,?_,?_⟩
  · intro j live ne
    by_cases eq : j = 4
    · subst j; exact out.symm
    exact (Function.update_of_ne eq _ _).trans ((kg j live).trans
      ((f.reg j (by simp [eq,ne])).trans (kd j live)))
  intro i hi
  exact (mg i (by omega)).trans ((congrFun f.mem_eq _).trans (md _ (by omega)))

def program : Block :=
  .seq setup <| .seq (send false) <| .seq (.op (.copy 5 17)) (send true)

def cost (a : Input) := 32+141*a.n+7*scanCost a.w a.pairs

theorem measured (h : Source N M w a p s) (fit : p+4*a.n+3 < 2^w) :
    ∃ t, ExecWithin w program s t (cost a) ∧ Pairs p a.pairs t ∧
      t.regs 6 = .inl p ∧ t.regs 4 = .inl (p+a.n+1+a.n+1) ∧
      (∀ i, Preserved i → t.regs i = s.regs i) ∧ Outside s t p (4*a.n+3) := by
  obtain ⟨u,up,su,us⟩ := h.first
  obtain ⟨v,vp,sv,vs⟩ := h.second
  obtain ⟨d,init,ptr,out,cdfData,tab,total,kd,md⟩ := setup_spec a.pos h.toBounds h.dst h.weights fit
  have cd : Capacity N M w a.n d :=
    ⟨⟨(kd 1 (by decide) (by decide)).trans h.one,(kd 2 (by decide) (by decide)).trans h.len⟩,
      (kd 23 (by decide) (by decide)).trans h.dim,(kd 19 (by decide) (by decide)).trans h.size,
      h.small,h.product,h.wide,h.rows⟩
  have zd := (kd 0 (by decide) (by decide)).trans h.zero
  obtain ⟨f,left,ptr',len,first,tot,kf,mf⟩ := send_spec cd zd ptr cdfData tab total
    ((kd 5 (by decide) (by decide)).trans up) (us.keep (fun i hi => md i (by omega))) out
    su le_rfl (by unfold base; omega) fit
  have rightPtr := (kf 17 (by decide) (by decide)).trans ((kd 17 (by decide) (by decide)).trans vp)
  have mv := exec_copy (dst := 5) rightPtr (by omega : v+offset N M < 2^w)
  let g := f.set 5 (.inl (v+offset N M))
  have cg : Capacity N M w a.n g :=
    ⟨⟨(kf 1 (by decide) (by decide)).trans cd.one,(kf 2 (by decide) (by decide)).trans cd.len⟩,
      (kf 23 (by decide) (by decide)).trans cd.dim,(kf 19 (by decide) (by decide)).trans cd.size,
      h.small,h.product,h.wide,h.rows⟩
  have start := (kf 6 (by decide) (by decide)).trans ptr
  obtain ⟨t,right,last,len',second,_,kt,mt⟩ := send_spec (a := a) (q := v) cg
    ((kf 0 (by decide) (by decide)).trans zd) start (fun j => (mf _ (by omega)).trans (cdfData j))
    (fun j hj => (mf _ (by unfold base; omega)).trans (tab j hj)) tot rfl
    (vs.keep (fun i hi => (mf _ (by omega)).trans (md _ (by omega)))) ptr' sv (by omega)
    (by unfold base; omega) fit
  have work : cost a = 35*a.n+17+(3+price a false+(1+(3+price a true))) := by
    simp [cost,price,extra,scanCost,Input.pairs]
    omega
  rw [work]
  refine ⟨_,init.seq (left.seq (mv.within.seq right)),
    ⟨(mt _ (by omega)).trans len,fun i => (mt _ (by omega)).trans (first i),len',second⟩,
    (kt 6 (by decide) (by decide)).trans start,last,?_,?_⟩
  · intro j hj
    have facts : ∀ j : Reg, Preserved j → Live j ∧ j ≠ 4 ∧ j ≠ 5 ∧ j ≠ 6 := by decide
    obtain ⟨live,n4,n5,n6⟩ := facts j hj
    rw [kt j live n4]
    simp [g,Data.set,n5,kf j live n4,kd j live n6]
  intro i hi
  exact (mt _ (by omega)).trans ((mf _ (by omega)).trans (md _ (by omega)))

end
end GraphAlgorithms.Quantile.Machine.Bucket

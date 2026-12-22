import Algorithms.Laplacian.Factor.LowDegree.Ledger

/-! Test twice the live degree sum against degree times pool size. The
comparison uses word arithmetic even when the total is zero. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section
variable {n M N q w : ℕ} {x : Arena (n+1) M} {s : D}
    {V : Finset (Fin (n+1))} {a : Store (n+1)} {L : Bag (n+1)}
    {v : Fin (q+1) → Fin (n+1)}

def choices (V : Finset (Fin N)) (a : Store N) (v : Fin q → Fin N) :=
  Finset.univ.filter fun i => v i ∈ Low.eligible V a

theorem choices_mem (i : Fin (q+1)) : i ∈ choices V a v ↔ v i ∈ Low.eligible V a := by
  simp [choices]

theorem image (h : Pool.Machine.Stored V v x.pool s) (a : Store (n+1)) :
    (choices V a v).image v = Low.eligible V a := by
  ext i
  constructor
  · intro hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    exact (choices_mem j).mp hj
  intro hi
  obtain ⟨j,rfl⟩ := (h.mem i).mp (Low.member hi)
  exact Finset.mem_image.mpr ⟨j,(choices_mem _).mpr hi,rfl⟩

theorem pool_size (h : Pool.Machine.Stored V v x.pool s) : V.card = q+1 := by
  have eq : V = Finset.univ.image v := by ext i; simp [h.mem]
  rw [eq,Finset.card_image_of_injective _ h.inj,Finset.card_univ,Fintype.card_fin]

theorem many (h : Pool.Machine.Stored V v x.pool s) (a : Store (n+1)) :
    q+1 ≤ 2*(choices V a v).card := by
  have le := Low.half V a
  rw [pool_size h,← image h a,Finset.card_image_of_injective _ h.inj] at le
  exact le

def coreCode : Block := .seq (loadAt 10 10 20 9) <|
  .seq (loadAt 11 11 14 9) <| .seq (.op (.alu .wordSub 11 ![10,11]))
    (.op (.alu .wordMul 11 ![11,2]))

def inspect : Block :=
  .seq locate <| .seq (loadAt 9 9 4 8) <| .seq coreCode <| .seq (loadAt 10 10 14 23)
    (.op (.alu .wordAdd 10 ![10,10]))

theorem inspect_spec (h : Header x s) (pool : Pool.Machine.Stored V v x.pool s)
    (rows : Rows ((n+1)*M) x.rows L s) (ledger : Counters x V a L s)
    (off : base x+(n+1)+2 = x.pool) (fit : x.high < 2^w)
    (hq : q+1 ≤ n) (le : a.edges.length ≤ M) (hist : L.length ≤ (n+1)*M)
    (i : Fin (q+1)) (idx : s.regs 8 = .inl i.val) :
    ∃ y, Exec w inspect s y 16 ∧
      (belowLength 10 11).eval w y = some (decide (i ∉ choices V a v)) := by
  have eq := x.layout
  let k := v i
  have hk := (pool.mem k).mpr ⟨i,rfl⟩
  obtain ⟨b,stale,sub⟩ := ledger.row k hk
  have len : degree L k ≤ (n+1)*M := (count_le L k).trans hist
  have d := fits k le
  have sum : Low.total a.edges ≤ 2*a.edges.length := handshake _ _
  have prod := Nat.mul_le_mul d (hq.trans (Nat.le_succ _))
  rw [mul_comm M] at prod
  change degree a.edges k * (q+1) ≤ (n+1)*M at prod
  obtain ⟨y,run,ptr⟩ := locate_spec h off fit
  have g := Frame.scratch run.within {14} (by decide)
  have read := exec_loadWordAt (dst := 9) (tmp := 9) ((g.reg 4 (by decide)).trans pool.base)
    ((g.reg 8 (by decide)).trans idx) (by omega : x.pool+i.val < 2^w)
    (by omega : k.val < 2^w) ((congrFun g.mem_eq _).trans (pool.labels i))
  let z := (y.set 9 (.inl (x.pool+i.val))).set 9 (.inl k.val)
  let live := ((((z.set 10 (.inl (x.rows+k.val))).set 10 (.inl (degree L k))).set 11
    (.inl (base x+k.val))).set 11 (.inl b)).set 11 (.inl (degree L k-b))
  let t := live.set 11 (.inl (degree a.edges k*(q+1)))
  have core : Exec w coreCode z t 6 :=
    thenDo 4 (exec_loadWordAt (dst := 10) (tmp := 10) (base := 20) (index := 9)
      (a := x.rows) (i := k.val) ((g.reg 20 (by decide)).trans h.lengths) rfl
      (by omega : x.rows+k.val < 2^w) (by omega : degree L k < 2^w)
      ((congrFun g.mem_eq _).trans (rows k).len)) <|
    thenDo 2 (exec_loadWordAt (dst := 11) (tmp := 11) (base := 14) (index := 9)
      (a := base x) (i := k.val) (by exact ptr) rfl (by omega) (by omega : b < 2^w)
      (by exact (congrFun g.mem_eq _).trans stale)) <|
    thenDo 1 (exec_wordSub (dst := 11) (a := 10) (b := 11) (i := degree L k) (j := b)
      rfl rfl (by omega) (by omega))
      (exec_wordMul (w := w) (s := live) (dst := 11) (a := 11) (b := 2)
        (i := degree a.edges k) (j := q+1)
        (by exact congrArg Sum.inl (show degree L k-b = degree a.edges k by omega))
        (by exact (g.reg 2 (by decide)).trans pool.size) (by omega) (by omega) (by omega))
  have get := exec_loadWordAt (s := t) (dst := 10) (tmp := 10) (base := 14) (index := 23)
    (a := base x) (i := n+1) ptr ((g.reg 23 (by decide)).trans h.dim)
    (by omega : base x+(n+1) < 2^w) (by omega : Low.total a.edges < 2^w)
    ((congrFun g.mem_eq _).trans ledger.value)
  let u := (t.set 10 (.inl (base x+(n+1)))).set 10 (.inl (Low.total a.edges))
  have dbl := exec_wordAdd (x := u) (dst := 10) (a := 10) (b := 10) (u := Low.total a.edges)
    (v := Low.total a.edges) rfl rfl (by omega : Low.total a.edges + Low.total a.edges < 2^w)
  have cmp := wordLt_eval (s := u.set 10 (.inl (Low.total a.edges+Low.total a.edges)))
    (idx := 10) (len := 11) (by omega : Low.total a.edges+Low.total a.edges < 2^w)
    (by omega : degree a.edges k*(q+1) < 2^w) rfl rfl
  refine ⟨_,run.seq (read.seq (core.seq (get.seq dbl))),cmp.trans ?_⟩
  simp [choices_mem,Low.eligible,hk,pool_size pool,ledger.closed.sum,two_mul,k]

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.LowPivot

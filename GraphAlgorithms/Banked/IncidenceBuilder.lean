import GraphAlgorithms.Banked.IncidenceStart

/-! A single extended RAM program for the grounded sampled builder.
The pathwise theorem holds for every initial scratch memory. -/
namespace GraphAlgorithms.Elim.Incidence
open RealRAM
noncomputable section
open MatrixAlgorithms.SparseFactor GraphAlgorithms.Schur
variable {n m r p : ℕ} {G : Graph n m} {d b : Vec n} {s t : Memory}

def restore : Extended 0 := .storeNat 0 (.lit 0) (.sub (header 0) (.lit 1))
def builder := init ;; loop ;; restore
def budget (n m r : ℕ) (z : Store (n+1)) :=
  initTime n m r + (3 + 84*((m+n)*r) + loopTime n z + 6)

def outcome (G : Graph n m) (d : Vec n) (pos : ∀ i, 0 < d i) (hr : 0 < r)
    (w : Supply (n+1) ((m+n)*r)) :=
  follow w Fin.succ (Nat.le_succ n) (Elim.setup G d pos r hr)
    (split_size (grounded G d (fun i => (pos i).le)) r hr)

theorem Packed.restore {a : Store (n+1)} (h : Packed ∅ a s) :
    Packed ∅ a (RealRAM.run Incidence.restore emptyEnv s).value := by
  obtain ⟨l,tab,sz,eq⟩ := h.ops
  exact ⟨h.nn,h.zero,h.piv,l,⟨tab.count,tab.dst,tab.src,tab.weight⟩,sz,eq⟩

theorem preserve (h : Input G d b s) (f : Frame builder.writes s t)
    (dim : t.nat 0 0 = n) (len : t.nat 0 1 = m) : Input G d b t := by
  refine ⟨⟨dim,len,fun i => (congrFun (f.nat 1 ?_) _).trans (h.graph.src i),
    fun i => (congrFun (f.nat 2 ?_) _).trans (h.graph.dst i),
    fun i => (congrFun (f.scalar 0 ?_) _).trans (h.graph.weight i)⟩,
    fun i => (congrFun (f.scalar 4 ?_) _).trans (h.diag i),
    fun i => (congrFun (f.scalar 5 ?_) _).trans (h.rhs i)⟩
  all_goals simp [builder,init,seed,label,clear,populate,insertEdge,stage,placeCopies,
    repeatEdge,loop,Code.times,body,choose,ticket,Pool.program,Pool.pop,Pool.rank,Pool.loop,Pool.half,
    updateRow,collect,readRow,visit,accept,depth,tick,double,feed,RAM.program,
    Quantile.program,Quantile.phase,Quantile.scan,Quantile.scanBody,Quantile.body,
    Quantile.search,Quantile.bisect,Quantile.bank,RAM.emit,RAM.writeEdge,commit,
    scatter,addEdge,appendOne,mark,output,emitOps,emitOp,writeOp,save,restore,
    Code.writes,Region.union,scalarBank]

def Source (G : Graph n m) (d b : Vec n) (p r : ℕ) (w : Supply (n+1) ((m+n)*r)) : Assertion :=
  fun s => Input G d b s ∧ s.nat 0 2 = p ∧ s.nat 0 4 = r ∧ Loaded w s

theorem builder_spec {w : Supply (n+1) ((m+n)*r)} (pos : ∀ i, 0 < d i) (hr : 0 < r)
    (src : Source G d b p r w s) :
    let z := outcome G d pos hr w
    let u := RealRAM.run builder emptyEnv s
    Path (Elim.active n) (Elim.setup G d pos r hr) z ∧
      Input G d b u.value ∧ u.value.nat 0 2 = p ∧ Packed ∅ z u.value ∧
      u.usage.steps ≤ budget n m r z := by
  obtain ⟨inp,prec,cnt,sup⟩ := src
  obtain ⟨state,len,same,c₁⟩ := init_spec pos hr inp cnt sup
  let A := grounded G d (fun i => (pos i).le)
  have le := split_size A r hr
  obtain ⟨path,packed,hdr,c₂⟩ := loop_spec (Nat.le_succ n) le state
  let t := (RealRAM.run init emptyEnv s).value
  let u := (RealRAM.run loop emptyEnv t).value
  have dim : u.nat 0 0 = n+1 := (hdr 0 (by decide)).trans state.rows.dim
  have done : (RealRAM.run restore emptyEnv u).value.nat 0 0 = n := by
    change u.nat 0 0 - 1 = n
    rw [dim,Nat.add_sub_cancel]
  have f := (init.frame emptyEnv s).union
    ((loop.frame emptyEnv t).union (restore.frame emptyEnv u))
  have keep := preserve inp f done ((hdr 1 (by decide)).trans len)
  have pot : 42 * potential (split A r hr) (Elim.active n) ≤ 84*((m+n)*r) := by
    have x := (handshake (split A r hr) (Elim.active n)).trans (Nat.mul_le_mul_left 2 le)
    unfold potential
    omega
  simp only [builder,seq_result,Usage.append]
  exact ⟨path,keep,(hdr 2 (by decide)).trans (same.trans prec),packed.restore,
    Nat.add_le_add c₁ (Nat.add_le_add_right (c₂.trans
      (Nat.add_le_add_right (Nat.add_le_add_left pot 3) _)) 6)⟩

theorem Packed.good {z : Store (n+1)} {F : Factor n} {A : Mat n}
    (h : Packed ∅ z s) (ops : F.ops = z.ops.filterMap project)
    (piv : ∀ i, F.pivot i = 2 * z.diag i.succ) (g : Good F A) :
    ∃ L : Factor n, Stored L s ∧ Good L A ∧ L.ops.length ≤ z.draws := by
  obtain ⟨l,tab,sz,eq⟩ := h.ops
  rw [← ops] at eq
  refine ⟨⟨l,F.pivot,F.pos⟩,⟨tab.count,tab.dst,tab.src,tab.weight,
    fun i => (h.piv i (by simp)).trans (piv i).symm⟩,?_,sz⟩
  intro x
  simpa only [transpose_action eq] using g x

end
end GraphAlgorithms.Elim.Incidence

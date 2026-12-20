import GraphAlgorithms.Banked.IncidenceEmit

/-! One paid iteration, including selection and factor output. -/
namespace GraphAlgorithms.Elim.Incidence
open RealRAM
noncomputable section
open Finset MatrixAlgorithms.SparseFactor
variable {n M q : ℕ} {V D : Finset (Fin (n+1))} {a : Store (n+1)}
  {s t : Memory} {w : Supply (n+1) M} {H : Bag (n+1)}
  {v : Fin q → Fin (n+1)} {W : Region}

structure Packed (V : Finset (Fin (n+1))) (a : Store (n+1)) (s : Memory) : Prop where
  nn : ∀ i, 0 ≤ a.diag i
  zero : ∀ i ∈ V, a.diag i = 0
  piv : ∀ i : Fin n, i.succ ∉ V → s.scalar 1 i = 2 * a.diag i.succ
  ops : ∃ l : List (Edit n), Table l s ∧ l.length ≤ a.draws ∧
    MatrixAlgorithms.SparseFactor.run l = MatrixAlgorithms.SparseFactor.run (a.ops.filterMap project)

theorem Packed.frame (h : Packed V a s) (f : Frame W s t)
    (h₀ : ¬W (.nat 0)) (h₃ : ¬W (.nat 3)) (h₄ : ¬W (.nat 4))
    (p : ¬W (.scalar 1)) (c : ¬W (.scalar 3)) : Packed V a t := by
  obtain ⟨l,g,sz,eq⟩ := h.ops
  refine ⟨h.nn,h.zero,fun i hi => ?_,l,?_,sz,eq⟩
  · rw [f.scalar _ p,h.piv i hi]
  exact ⟨(congrFun (f.nat _ h₀) _).trans g.count,
    fun i hi => (congrFun (f.nat _ h₃) _).trans (g.dst i hi),
    fun i hi => (congrFun (f.nat _ h₄) _).trans (g.src i hi),
    fun i hi => (congrFun (f.scalar _ c) _).trans (g.weight i hi)⟩

theorem pack_step {le : a.edges.length ≤ M} {k : Fin (n+1)}
    (h : Packed V a s) (hk : k ∈ V) (away : k ≠ 0)
    (chosen : s.nat 18 0 = k.val) (src : (RAM.Source (n+1)).holds (input w k le) s) :
    let r := RealRAM.run output emptyEnv s
    Header s r.value ∧ Packed (V.erase k) (a.step k (pairs w k le)) r.value ∧
      r.usage.steps ≤ 20 + degree a.edges k * 47 := by
  cases k using Fin.cases with
  | zero => contradiction
  | succ j =>
    obtain ⟨l,tab,sz,eq⟩ := h.ops
    obtain ⟨hdr,out,piv,tm⟩ := output_spec (h.zero _ hk) chosen src tab
    refine ⟨hdr,⟨?_,?_,?_,l ++ rawColumn a j,out,?_,?_⟩,tm⟩
    · intro i
      by_cases e : i = j.succ
      · simpa [Store.step,e,Store.pivot_eq] using!
          (GraphAlgorithms.Schur.system_network (graph a.edges) _ h.nn).diag j.succ
      simpa [Store.step,e] using h.nn i
    · intro i hi
      obtain ⟨ne,mem⟩ := mem_erase.mp hi
      simpa [Store.step,ne] using h.zero i mem
    · intro i hi
      rw [piv]
      by_cases e : i = j
      · simp [e,Store.step]
      simp [Store.step,e,h.piv i (fun mem => hi (mem_erase.mpr ⟨by simpa using e,mem⟩))]
    · rw [List.length_append]
      exact Nat.add_le_add sz (raw_size a j)
    · simp only [Store.step,List.filterMap_append]
      funext x
      rw [show MatrixAlgorithms.SparseFactor.run (l ++ rawColumn a j) x =
        MatrixAlgorithms.SparseFactor.run (rawColumn a j) (MatrixAlgorithms.SparseFactor.run l x) by
          simp [MatrixAlgorithms.SparseFactor.run],eq,raw_action a j h.nn]
      simp [MatrixAlgorithms.SparseFactor.run]

theorem stored_frame (h : Pool.Stored V v s) (f : Frame W s t)
    (c : ¬W (.nat 20)) (b : ¬W (.nat 19)) : Pool.Stored V v t :=
  ⟨(congrFun (f.nat _ c) _).trans h.size,
    fun i => (congrFun (f.nat _ b) _).trans (h.labels i),h.inj,h.mem⟩

def ticket : Extended 0 := .store 18 (.lit 0) (.load 24 (.sub Pool.count (.lit 1)))
def choose := ticket ;; Pool.program
def body := choose ;; updateRow ;; output

def slot (w : Supply (n+1) M) (h : q+1 ≤ n+1) : Fin (q+1) :=
  Pool.slot (w.pick ⟨q,h⟩).val (w.pick ⟨q,h⟩).property

theorem choose_spec {v : Fin (q+1) → Fin (n+1)} (hq : q+1 ≤ n+1)
    (h : Pool.Stored V v s) (sup : Loaded w s) :
    let r := RealRAM.run choose emptyEnv s
    let i := slot w hq
    r.value.nat 18 0 = (v i).val ∧ Pool.Stored (V.erase (v i)) (v ∘ Pool.remove i) r.value ∧
    r.usage.steps ≤ 7 + poolFee (q+1) := by
  let u := (RealRAM.run ticket emptyEnv s).value
  have p : Pool.Stored V v u := ⟨h.size,h.labels,h.inj,h.mem⟩
  have val : u.scalar 18 0 = (w.pick ⟨q,hq⟩).val := by
    change (s.write 18 0 (s.scalar 24 (s.nat 20 0 - 1))).scalar 18 0 = _
    simp [Memory.write,h.size,sup.pick ⟨q,hq⟩]
  obtain ⟨_,pick,rest,c,_⟩ := Pool.measured v _ (w.pick ⟨q,hq⟩).property p val
  exact ⟨pick,rest,Nat.add_le_add_left c 7⟩

structure State (w : Supply (n+1) M) (V : Finset (Fin (n+1))) (v : Fin q → Fin (n+1))
    (a : Store (n+1)) (D : Finset (Fin (n+1))) (H : Bag (n+1)) (s : Memory) : Prop where
  pool : Pool.Stored V v s
  rows : Rows H s
  marked : Marked D s
  packed : Packed V a s
  tape : Loaded w s
  edges : live D H = a.edges
  fresh : ∀ k ∈ V, k ∉ D
  ground : 0 ∉ V

local macro "banks" : tactic => `(tactic|
  simp [body,choose,ticket,Pool.program,Pool.pop,Pool.rank,Pool.loop,Pool.half,
    updateRow,collect,readRow,visit,accept,depth,tick,double,feed,RAM.program,
    Quantile.program,Quantile.phase,Quantile.scan,Quantile.scanBody,Quantile.body,
    Quantile.search,Quantile.bisect,Quantile.bank,RAM.emit,RAM.writeEdge,commit,
    scatter,addEdge,appendOne,mark,output,emitOps,emitOp,writeOp,save,
    Code.writes,Region.union,scalarBank])

theorem rows_output (rows : Rows H s) (f : Frame output.writes s t) (hdr : Header s t) :
    Rows H t := by
  refine ⟨(hdr 0 (by decide)).trans rows.dim,fun j => ⟨?_,?_⟩⟩
  · exact (congrFun (f.nat 21 (by banks)) _).trans (rows.row j).len
  intro l hl
  exact ⟨(congrFun (f.nat 22 (by banks)) _).trans ((rows.row j).cells l hl).1,
    (congrFun (f.scalar 22 (by banks)) _).trans ((rows.row j).cells l hl).2⟩

def price (q old d : ℕ) := 53 + poolFee q + 42*old + 161*d + batchCost d

private theorem pay_body (q u d : ℕ) :
    7 + poolFee q + (work u d + (3 + d * 22) + (20 + d * 47)) ≤ price q u d := by
  unfold price work
  omega

theorem seq_result (p q : Extended 0) (s : Memory) :
    RealRAM.run (p ;; q) emptyEnv s =
      let x := RealRAM.run p emptyEnv s
      let y := RealRAM.run q emptyEnv x.value
      ⟨y.value,x.usage.append y.usage⟩ := rfl

theorem Header.before {u : Memory} (f : Frame W s t) (hn : ¬W (.nat 0)) (h : Header t u) :
    Header s u := fun i hi => (h i hi).trans (congrFun (f.nat _ hn) i)

theorem body_spec {v : Fin (q+1) → Fin (n+1)} (hq : q+1 ≤ n+1)
    (le : a.edges.length ≤ M) (h : State w V v a D H s) :
    let i := slot w hq
    let k := v i
    let z := pairs w k le
    let r := RealRAM.run body emptyEnv s
    State w (V.erase k) (v ∘ Pool.remove i) (a.step k z)
      (insert k D) (H ++ batch a.edges k z) r.value ∧
    Header s r.value ∧ r.usage.steps ≤ price (q+1) (degree H k) (degree a.edges k) := by
  simp only [body,seq_result,Usage.append]
  let i := slot w hq
  let k := v i
  have hk := (h.pool.mem k).mpr ⟨i,rfl⟩
  obtain ⟨chosen,rest,cp⟩ := choose_spec hq h.pool h.tape
  let r := RealRAM.run choose emptyEnv s
  have f := choose.frame emptyEnv s
  have ready : Ready D H k r.value := by
    refine ⟨h.rows.frame f ?_ ?_ ?_ ?_,h.marked.frame f ?_,chosen⟩
    all_goals banks
  have loaded := h.tape.frame f (by banks) (by banks) (by banks)
  obtain ⟨rows,marks,edges,pos,src,cu⟩ := updateRow_spec w (h.fresh k hk) h.edges le ready loaded
  let u := RealRAM.run updateRow emptyEnv r.value
  have fr := updateRow.frame emptyEnv r.value
  have g := f.union fr
  have before : Packed V a u.value :=
    h.packed.frame g (by banks) (by banks) (by banks) (by banks) (by banks)
  obtain ⟨hdr,out,co⟩ := pack_step before hk (fun eq => h.ground (eq ▸ hk)) pos src
  have b := output.frame emptyEnv u.value
  have c := fr.union b
  have d := f.union c
  refine ⟨⟨stored_frame rest c (by banks) (by banks),?_,marks.frame b (by banks),out,
    h.tape.frame d (by banks) (by banks) (by banks),edges,?_,
    fun mem => h.ground (mem_of_mem_erase mem)⟩,
    Header.before g (by banks) hdr,
    (Nat.add_le_add cp (Nat.add_le_add cu co)).trans ?_⟩
  · exact rows_output rows b hdr
  · intro j hj
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    exact fun z => (mem_insert.mp z).elim ne (h.fresh j mem)
  exact pay_body _ _ _

end
end GraphAlgorithms.Elim.Incidence

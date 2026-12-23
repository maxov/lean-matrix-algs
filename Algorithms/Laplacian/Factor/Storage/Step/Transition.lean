import Algorithms.Laplacian.Factor.Storage.Step.Scatter

/-! A pivot changes the pool. Projection packs the eliminated column before
any sampling takes place. Only the appended edges depend on the draws. -/
namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic

variable {M w n q : ℕ} {s u : D} {x : Arena (n+1) M} {a : Store (n+1)}
    {V dead : Finset (Fin (n+1))} {H : Bag (n+1)} {source : D → Prop}
    {v : Fin (q+1) → Fin (n+1)}

/-- The projection and the retained factor do not depend on the future sample. -/
theorem StateWith.project (h : StateWith x source V v a dead H s) (i : Fin (q+1))
    (reader : Ready x (v i) u) (size : u.regs 19 = .inl M) (mem : Outside s u x.pool (n+1))
    (le : a.edges.length ≤ M) (fit : x.high < 2^w) :
    let k := v i
    ∃ t, ExecWithin w projectRow u t (7+19*degree H k+(16+17*degree a.edges k)) ∧
      Ready x k t ∧ t.regs 19 = .inl M ∧ t.regs 14 = u.regs 14 ∧
      t.regs 2 = .inl (degree a.edges k) ∧ Indices t x.ends (endpoint a.edges k) ∧
      Holds t x.wt (weights a.edges k) ∧
      (∀ z, Packed (V.erase k) (a.step k z) x.factor ((n+1)*M) t) ∧
      Rows ((n+1)*M) x.rows H t ∧ Marked dead x.flags t ∧
      (∀ j, j < x.ends → t.mem j = u.mem j) := by
  let k := v i
  have hk := (h.pool.mem k).mpr ⟨i,rfl⟩
  have eq := x.layout
  have hc := h.history
  have dc := h.draws
  rw [Nat.succ_mul] at hc dc
  have rows := h.rows.keep (t := u) (by omega) (fun j lo _ => mem j (by omega))
  have flags : Marked dead x.flags u := fun j => (mem _ (by omega)).trans (h.marked j)
  have factor := h.packed.keep (t := u) (by omega) (fun j lo _ => mem j (by omega))
  obtain ⟨t,run,r,m,num,len,labels,wt,packed,keep⟩ := projectRow_spec reader size rows flags
    factor h.edges hk (h.fresh k hk) (fun e => h.ground (e ▸ hk))
    (by omega) (by omega) le fit (fun j => (j,j))
  exact ⟨t,run,r,m,num,len,labels,wt,fun _ => ⟨packed.nn,packed.zero,packed.pivot,packed.ops⟩,
    rows.keep (by omega) (fun j _ hi => keep j hi),fun j => (keep _ (by omega)).trans (flags j),keep⟩

/-- Scatter the sampled edges and close a round. Each sampler owns the
prefix below the pool, so the new source can be supplied after the write. -/
theorem StateWith.advance {y g d : D} {b : Star (n+1)} (h : StateWith x source V v a dead H s)
    (i : Fin (q+1)) (z : Tape (degree a.edges (v i))) (bound : degree a.edges (v i) ≤ M)
    (hq : q ≤ n+1) (fit : x.high < 2^w)
    (pool : Pool.Machine.Stored (V.erase (v i)) (v ∘ Pool.remove i) x.pool u)
    (labels : ∀ j, j < x.ends → y.mem j = u.mem j)
    (rows : Rows ((n+1)*M) x.rows H y)
    (factor : Packed (V.erase (v i)) (a.step (v i) z) x.factor ((n+1)*M) y)
    (header : Header x g) (left : g.regs 18 = .inl q) (len : g.regs 2 = .inl b.input.n)
    (out : Clique.Result b x.scratch d g)
    (size : b.input.n = degree a.edges (v i)) (edges : List.ofFn b.edge = batch a.edges (v i) z)
    (flags : Marked (insert (v i) dead) x.flags g)
    (keep : ∀ j, x.pool ≤ j → j < x.scratch → j ≠ x.flags+(v i).val → g.mem j = y.mem j) :
    ∃ t, ExecWithin w commit g t (33*b.input.n+3+3) ∧
      Outside g t x.rows (x.ends-x.rows) ∧
      ∀ {next : D → Prop}, next t →
        StateWith x next (V.erase (v i)) (v ∘ Pool.remove i) (a.step (v i) z)
          (insert (v i) dead) (H ++ batch a.edges (v i) z) t := by
  have eq := x.layout
  have hc := h.history
  have dc := h.draws
  rw [Nat.succ_mul] at hc dc
  have rg := rows.keep (t := g) (by omega) (fun j lo hi => keep j (by omega) (by omega) (by omega))
  obtain ⟨t,run,ht,num,base,new,mt⟩ := commit_spec header left len out rg
    (by omega) hq (by omega) fit
  rw [edges] at new
  refine ⟨t,run,mt,fun {_} tape =>
    ⟨ht,⟨ht.one,num,base,?_,pool.inj,pool.mem⟩,new,fun j => (mt _ (by omega)).trans (flags j),
      ?_,tape,?_,?_,fun hz => h.ground (Finset.mem_of_mem_erase hz),?_,?_⟩⟩
  · intro j
    exact (mt _ (by omega)).trans ((keep _ (by omega) (by omega) (by omega)).trans
      ((labels _ (by omega)).trans (pool.labels j)))
  · exact factor.keep (by change a.draws + degree a.edges (v i) ≤ _; omega)
      (fun j lo hi => (mt j (by omega)).trans (keep j (by omega) (by omega) (by omega)))
  · have insert (E : Bag (n+1)) (e : live dead H = E) (z : Tape (degree E (v i))) :
        live (insert (v i) dead) (H ++ batch E (v i) z) = Elim.update E (v i) z := by
      subst E
      exact insert_batch dead H (v i) z
    exact insert _ h.edges z
  · intro j hv
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hv
    exact fun hj => (Finset.mem_insert.mp hj).elim ne (h.fresh j mem)
  · rw [List.length_append,show (batch a.edges (v i) z).length = degree a.edges (v i) from List.length_ofFn]
    omega
  change a.draws + degree a.edges (v i) + q*M ≤ _
  omega

end GraphAlgorithms.Elim.Incidence.Machine

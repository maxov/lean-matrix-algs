import Algorithms.Laplacian.Factor.Storage.Step.Scatter

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {M w n q : ℕ} {s t : D} {x : Arena (n+1) M} {a : Store (n+1)} {k : Fin (n+1)}
  {V dead : Finset (Fin (n+1))} {H : Bag (n+1)} {supply : Supply (n+1) M}
  {v : Fin q → Fin (n+1)}

def round : Block := .seq choose (.seq projectRow (.seq sample commit))

def price (q h d : ℕ) := Pool.Machine.fee q + 58 + 19*h + 50*d + batchCost d

theorem round_spec {v : Fin (q+1) → Fin (n+1)} (h : State x supply V v a dead H s)
    (hq : q+1 ≤ n+1) (le : a.edges.length ≤ M) (fit : x.high < 2^w) :
    let i := slot supply hq
    let k := v i
    let z := pairs supply k le
    ∃ t, ExecWithin w round s t (price (q+1) (degree H k) (degree a.edges k)) ∧
      State x supply (V.erase k) (v ∘ Pool.remove i) (a.step k z) (insert k dead)
        (H ++ batch a.edges k z) t ∧ (∀ j, j < x.pool → t.mem j = s.mem j) := by
  let i := slot supply hq
  let k := v i
  let z := pairs supply k le
  let b := input supply k le
  have hk := (h.pool.mem k).mpr ⟨i,rfl⟩
  have away : k ≠ 0 := fun e => h.ground (e ▸ hk)
  have eq := x.layout
  have bound : degree a.edges k ≤ M := fits k le
  have d : b.input.n = degree a.edges k := rfl
  have hc := h.history
  have dc := h.draws
  rw [Nat.succ_mul] at hc dc
  obtain ⟨u,first,pool,left,size,reader,mu⟩ := choose_spec h.header h.pool h.tape hq fit
  have ru := h.rows.keep (t := u) (by omega) (fun j lo _ => mu j (by omega))
  have fu : Marked dead x.flags u := fun j => (mu _ (by omega)).trans (h.marked j)
  have pu := h.packed.keep (t := u) (by omega) (fun j lo _ => mu j (by omega))
  obtain ⟨y,second,ry,sy,ly,len,labels,wt,packed,my⟩ := projectRow_spec reader size ru fu pu
    h.edges hk (h.fresh k hk) away (by omega) (by omega) le fit z
  have ty := h.tape.keep (t := y) (fun j hj => (my j (by omega)).trans (mu j (.inl hj)))
  have fy : Marked dead x.flags y := fun j => (my _ (by omega)).trans (fu j)
  obtain ⟨d₀,g,third,hg,lg,ng,fg,out,mg⟩ := sample_spec (L := a.edges)
    (u := b.input.u) (v := b.input.v) (hu := b.input.hu) (hv := b.input.hv)
    ry sy (ly.trans left) len labels wt (fun j => ty.u k (j.castLE bound))
    (fun j => ty.v k (j.castLE bound)) fy (by omega) le fit
  have rg := ru.keep (t := g) (by omega) (fun j lo hi =>
    (mg j (by omega) (by omega)).trans (my j hi))
  obtain ⟨t,fourth,ht,num,base,rows,mt⟩ := commit_spec hg lg ng out rg
    (by change H.length+degree a.edges k ≤ _; omega) (by omega) bound fit
  have low (j) (hj : j < x.flags) : t.mem j = u.mem j :=
    (mt j (by omega)).trans ((mg j (by omega) (by omega)).trans (my j (by omega)))
  have pre (j) (hj : j < x.pool) : t.mem j = s.mem j :=
    (low j (by omega)).trans (mu j (.inl hj))
  have price_eq : price (q+1) (degree H k) (degree a.edges k) =
      7+Pool.Machine.fee (q+1)+6 + (7+19*degree H k+(16+17*degree a.edges k) +
      (2+(14+batchCost b.input.n) + (33*b.input.n+3+3))) := by unfold price; rw [d]; omega
  refine ⟨_,(first.seq (second.seq (third.seq fourth))).mono price_eq.ge,⟨ht,
    ⟨ht.one,num,base,fun j => (low _ (by omega)).trans (pool.labels j),pool.inj,pool.mem⟩,
    rows,fun j => (mt _ (by omega)).trans (fg j),?_,h.tape.keep pre,?_,?_,?_,?_,?_⟩,pre⟩
  · refine packed.keep (by change a.draws + degree a.edges k ≤ _; omega) ?_
    intro j lo hi
    exact (mt j (by omega)).trans (mg _ (by omega) (by omega))
  · have insert (L : Bag (n+1)) (e : live dead H = L) (t : Tape (degree L k)) :
        live (insert k dead) (H ++ batch L k t) = Elim.update L k t := by
      subst L
      exact insert_batch dead H k t
    exact insert _ h.edges z
  · intro j hv
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hv
    exact fun hj => (Finset.mem_insert.mp hj).elim ne (h.fresh j mem)
  · exact fun hz => h.ground (Finset.mem_of_mem_erase hz)
  · rw [List.length_append,show (batch a.edges k z).length = degree a.edges k from List.length_ofFn]
    omega
  change a.draws + degree a.edges k + q*M ≤ _
  omega

end
end GraphAlgorithms.Elim.Incidence.Machine

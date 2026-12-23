import Algorithms.Laplacian.Factor.Storage.Step.Transition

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
  have eq := x.layout
  have bound : degree a.edges k ≤ M := fits k le
  have d : b.input.n = degree a.edges k := rfl
  obtain ⟨u,first,pool,left,size,reader,mu⟩ := choose_spec h.header h.pool h.tape hq fit
  obtain ⟨y,second,ry,sy,ly,len,labels,wt,packed,ru,fy,my⟩ :=
    h.project i reader size mu le fit
  have ty := h.tape.keep (t := y) (fun j hj => (my j (by omega)).trans (mu j (.inl hj)))
  obtain ⟨d₀,g,third,hg,lg,ng,fg,out,mg⟩ := sample_spec (L := a.edges)
    (u := b.input.u) (v := b.input.v) (hu := b.input.hu) (hv := b.input.hv)
    ry sy (ly.trans left) len labels wt (fun j => ty.u k (j.castLE bound))
    (fun j => ty.v k (j.castLE bound)) fy (by omega) le fit
  obtain ⟨t,fourth,mt,advance⟩ := h.advance i z bound (by omega) fit pool my ru
    (packed z) hg lg ng out d rfl fg (fun j _ hi ne => mg j hi ne)
  have low (j) (hj : j < x.flags) : t.mem j = u.mem j :=
    (mt j (by omega)).trans ((mg j (by omega) (by omega)).trans (my j (by omega)))
  have pre (j) (hj : j < x.pool) : t.mem j = s.mem j :=
    (low j (by omega)).trans (mu j (.inl hj))
  have price_eq : price (q+1) (degree H k) (degree a.edges k) =
      7+Pool.Machine.fee (q+1)+6 + (7+19*degree H k+(16+17*degree a.edges k) +
      (2+(14+batchCost b.input.n) + (33*b.input.n+3+3))) := by unfold price; rw [d]; omega
  refine ⟨_,(first.seq (second.seq (third.seq fourth))).mono price_eq.ge,?_,pre⟩
  exact advance (h.tape.keep pre)

end
end GraphAlgorithms.Elim.Incidence.Machine

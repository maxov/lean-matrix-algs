import Algorithms.Laplacian.Factor.Storage.Step.Scatter

/-! Standalone star replacement at a given vertex. Only the two live
ticket prefixes are needed. No pivot pool or projected factor is assumed. -/
namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {M w n q : ℕ} {s t : D} {x : Arena (n+1) M} {a : Store (n+1)} {k : Fin (n+1)}
  {V dead : Finset (Fin (n+1))} {H : Bag (n+1)} {supply : Supply (n+1) M}
  {v : Fin q → Fin (n+1)}

def advance : Block := .seq readRow (.seq sample commit)

theorem advance_spec (h : Ready x k s) (size : s.regs 19 = .inl M)
    (left : s.regs 14 = .inl q) (hq : q ≤ n+1)
    (rows : Rows ((n+1)*M) x.rows H s) (flags : Marked dead x.flags s)
    (fresh : k ∉ dead) (le : (live dead H).length ≤ M)
    (space : H.length+degree (live dead H) k ≤ (n+1)*M) (fit : x.high < 2^w)
    {u v : Vec (degree (live dead H) k)} (hu : ∀ i, u i ∈ Set.Ico 0 1)
    (hv : ∀ i, v i ∈ Set.Ico 0 1) (first : Holds s (x.u+k.val*M) u)
    (second : Holds s (x.v+k.val*M) v) :
    let b := Elim.request (live dead H) k u v hu hv
    ∃ t, ExecWithin w advance s t (29+19*degree H k+33*b.input.n+batchCost b.input.n) ∧
      Rows ((n+1)*M) x.rows (H ++ batch (live dead H) k b.input.pairs) t ∧
      Marked (insert k dead) x.flags t ∧ Header x t ∧
      (∀ i, i < x.flags → t.mem i = s.mem i) := by
  have eq := x.layout
  have bound := fits k le
  have off := ticket_bound k M
  obtain ⟨d,scan,buf,keep,mem⟩ := readRow_spec h rows flags fresh (by omega) le_rfl
    (by omega) (by omega) (by omega : x.wt+degree (live dead H) k < 2^w)
  have first' : Holds d (x.u+k.val*M) u := fun i => (mem _ (.inl (by omega))).trans (first i)
  have second' : Holds d (x.v+k.val*M) v := fun i => (mem _ (.inl (by omega))).trans (second i)
  have flags' : Marked dead x.flags d := fun i => (mem _ (.inl (by omega))).trans (flags i)
  obtain ⟨_,y,draw,hy,ly,ny,fy,out,my⟩ := sample_spec (hu := hu) (hv := hv) (h.keep keep)
    ((keep 19 (by decide)).trans size) ((keep 14 (by decide)).trans left)
    buf.len buf.ends buf.weights first' second' flags' hq le fit
  have ry := rows.keep (t := y) (by omega)
    (fun j lo hi => (my j (by omega) (by omega)).trans (mem j (.inl hi)))
  obtain ⟨t,put,ht,_,_,result,mt⟩ := commit_spec hy ly ny out ry space hq bound fit
  exact ⟨_,(scan.seq (draw.seq put)).mono (by omega),result,
    fun i => (mt _ (.inl (by omega))).trans (fy i),ht,fun i hi =>
    (mt i (.inl (by omega))).trans ((my i (by omega) (by omega)).trans (mem i (.inl (by omega))))⟩

end
end GraphAlgorithms.Elim.Incidence.Machine

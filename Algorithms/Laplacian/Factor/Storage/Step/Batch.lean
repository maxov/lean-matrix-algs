import Algorithms.Laplacian.Factor.Storage.Step.Feed

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {M w n q : ℕ} {s t : D} {x : Arena (n+1) M} {a : Store (n+1)} {k : Fin (n+1)}
  {V dead : Finset (Fin (n+1))} {H : Bag (n+1)} {supply : Supply (n+1) M}
  {v : Fin q → Fin (n+1)}

def sample : Block := .seq mark (.seq feed Clique.program)

theorem sample_spec {L : Bag (n+1)} {u v : Vec (degree L k)}
    {hu : ∀ i, u i ∈ Set.Ico 0 1} {hv : ∀ i, v i ∈ Set.Ico 0 1}
    (h : Ready x k s) (size : s.regs 19 = .inl M) (left : s.regs 14 = .inl q)
    (len : s.regs 2 = .inl (degree L k)) (ends : Indices s x.ends (endpoint L k))
    (wt : Holds s x.wt (weights L k)) (firstTape : Holds s (x.u+k.val*M) u)
    (secondTape : Holds s (x.v+k.val*M) v)
    (flags : Marked dead x.flags s) (hq : q ≤ n+1) (le : L.length ≤ M)
    (fit : x.high < 2^w) :
    let b := Elim.request L k u v hu hv
    ∃ d t, ExecWithin w sample s t (2+(14+batchCost b.input.n)) ∧
      Header x t ∧ t.regs 18 = .inl q ∧ t.regs 2 = .inl b.input.n ∧
      Marked (insert k dead) x.flags t ∧ Clique.Result b x.scratch d t ∧
      (∀ i, i < x.scratch → i ≠ x.flags+k.val → t.mem i = s.mem i) := by
  have eq := x.layout
  let b := Elim.request L k u v hu hv
  have deg : b.input.n ≤ M := fits k le
  have lt := ticket_bound k M
  obtain ⟨u,d,m,r,first,second,dst,qleft,hd,num,weight,lab,fl,mem⟩ :=
    ticket_rows h size left len flags hq fit
  have src : Clique.Source b x.scratch d := by
    refine ⟨⟨⟨hd.one,num⟩,
      dst,⟨x.wt,weight,by omega,?_⟩,
      ⟨_,first,by omega,?_⟩,⟨_,second,by omega,?_⟩⟩,hd.zero,
      ⟨x.ends,lab,by omega,?_⟩⟩
    · exact fun i => (mem _ (by omega)).trans (wt i)
    · exact fun i => (mem _ (by omega)).trans (firstTape i)
    · exact fun i => (mem _ (by omega)).trans (secondTape i)
    exact fun i => (mem _ (by omega)).trans (ends i)
  obtain ⟨t,run,out⟩ := Clique.measured src
    (by omega : x.scratch+4*b.input.n+3 < 2^w) (by omega)
  refine ⟨d,t,m.within.seq (r.within.seq run),
    hd.keep (fun j hj => out.keep j (by unfold Quantile.Machine.Preserved; unfold HighReg at hj; omega)),
    (out.keep 18 (by decide)).trans qleft,(out.keep 2 (by decide)).trans src.len,
    fun j => (out.rest _ (by omega)).trans (fl j),out,
    fun i hi ne => (out.rest i (.inl hi)).trans (mem i ne)⟩

end
end GraphAlgorithms.Elim.Incidence.Machine

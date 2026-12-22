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
  obtain ⟨u,m,fl,f⟩ := mark_spec h flags fit
  have reader := h.keep (t := u) (by
    intro i hi
    apply f.reg
    exact (show ∀ j : Reg, Fixed j → j ∉ ({10} : Set Reg) by decide) _ hi)
  obtain ⟨d,r,first,second,dst,qleft⟩ := feed_spec reader ((f.reg 19 (by decide)).trans size)
    ((f.reg 14 (by decide)).trans left) hq fit
  have fr := Frame.scratch r.within {i | 4 ≤ i.val ∧ i.val ≤ 11 ∨ i = 17 ∨ i = 18} (by decide)
  have mem (i) (hi : i ≠ x.flags+k.val) : d.mem i = s.mem i :=
    (congrFun fr.mem_eq _).trans (f.mem i hi)
  have hd : Header x d := by
    have old : Header x u := ⟨reader.toPointers,reader.zero,(f.reg 19 (by decide)).trans size⟩
    apply old.keep
    intro i hi
    exact fr.reg i ((show ∀ j : Reg, HighReg j →
      j ∉ {i : Reg | 4 ≤ i.val ∧ i.val ≤ 11 ∨ i = 17 ∨ i = 18} by decide) i hi)
  have src : Clique.Source b x.scratch d := by
    refine ⟨⟨⟨hd.one,(fr.reg 2 (by decide)).trans ((f.reg 2 (by decide)).trans len)⟩,
      dst,⟨x.wt,(fr.reg 15 (by decide)).trans reader.weight,by omega,?_⟩,
      ⟨_,first,by omega,?_⟩,⟨_,second,by omega,?_⟩⟩,hd.zero,
      ⟨x.ends,(fr.reg 16 (by decide)).trans reader.lab,by omega,?_⟩⟩
    · exact fun i => (mem _ (by omega)).trans (wt i)
    · exact fun i => (mem _ (by omega)).trans (firstTape i)
    · exact fun i => (mem _ (by omega)).trans (secondTape i)
    exact fun i => (mem _ (by omega)).trans (ends i)
  obtain ⟨t,run,out⟩ := Clique.measured src
    (by omega : x.scratch+4*b.input.n+3 < 2^w) (by omega)
  refine ⟨d,t,m.within.seq (r.within.seq run),
    hd.keep (fun j hj => out.keep j (by unfold Quantile.Machine.Preserved; unfold HighReg at hj; omega)),
    (out.keep 18 (by decide)).trans qleft,(out.keep 2 (by decide)).trans src.len,
    fun j => (out.rest _ (by omega)).trans ((congrFun fr.mem_eq _).trans (fl j)),out,
    fun i hi ne => (out.rest i (.inl hi)).trans (mem i ne)⟩

end
end GraphAlgorithms.Elim.Incidence.Machine

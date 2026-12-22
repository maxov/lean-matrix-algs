import Algorithms.Graph.Congestion.WeightInput

/-! Activate only the current region's labels, scan the incidence
lists, and restore every touched sentinel. Successive calls can use
the same label table, even across levels and with empty regions. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Sequence RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    {G : Network V E} {n w a p r j : ℕ} {s t : D} {e : V ≃ Fin n}
    {q : Buckets V (E ⊕ E)} {P : V → V} {A : Finset V}

def weigh : Block :=
  .seq loadWeight <| .seq (SparseCopy.write true) <| .seq measure <|
  .seq (.op (.load 22 0)) <| .seq (.op (.copy 3 14)) (SparseCopy.write false)

theorem WeightInput.weigh (h : WeightInput G e q a p w s) (adj : G.Adjacency q)
    (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1) (base : s.regs 16 = .inl (r+n+n))
    (cur : s.regs 14 = .inl j) (len : s.regs 2 = .inl A.card) (sep : p+n ≤ r)
    (gap : r+n+n ≤ j) (fit : j+A.card < 2^w)
    (row : OutputsSlice s.mem r (Refinement.row e P)) (src : OutputsSlice s.mem j (vertices e A)) :
    ∃ t, ExecWithin w Traversal.weigh s t (29*G.regionSize A+20) ∧ t.mem = s.mem ∧
      t.regs 8 = .inr (G.weight P A) ∧ t.regs 11 = .inr 0 := by
  have length := (vertexOrder_perm A).length_eq.trans (length_toList _)
  have within (i) (mem : i ∈ SparseCopy.targets e p (vertexOrder A)) : p ≤ i ∧ i < p+n := by
    obtain ⟨v,_,rfl⟩ := mem
    dsimp only
    omega
  obtain ⟨d,load,same,start,stop,dst,prev,dir⟩ := h.load zero one base cur len sep gap fit
  have provided : SparseCopy.Provided true e p w (fun v => (e (P v)).val) d := by
    refine ⟨r,prev,sep,by omega,?_⟩
    exact fun v => (congrFun same _).trans (row_column row v)
  have stay (i : Reg) (ok : loadWeight.ops.all (fun op => decide (Frame.destination op ≠ some i))) :=
    Frame.saved load.within i ok
  obtain ⟨u,copy,written,fr⟩ := SparseCopy.write_spec (xs := vertexOrder A) provided
    (fun v => (e (P v)).isLt.trans (by omega)) dst ((stay 1 (by decide)).trans one)
    start (by rw [length]; exact stop) (by omega) (by omega) (by rw [same]; exact src)
  have keep (i) (out : i ∉ SparseCopy.targets e p (vertexOrder A)) : u.mem i = s.mem i :=
    (fr.mem i out).trans (congrFun same _)
  have labels : Column u (fun v => p+(e v).val) (Sum.inl ∘ Boundary.key) (restricted e P A) := by
    intro v
    by_cases hv : v ∈ A
    · simpa [restricted,hv,Boundary.key] using written v ((vertexOrder_perm A).mem_iff.mpr
        (mem_toList.mpr hv))
    have off : p+(e v).val ∉ SparseCopy.targets e p (vertexOrder A) := by
      rintro ⟨x,hx,eq⟩
      have : x = v := e.injective (Fin.ext (Nat.add_left_cancel eq))
      subst x
      exact hv (mem_toList.mp ((vertexOrder_perm A).mem_iff.mp hx))
    simpa [restricted,hv,Boundary.key] using (keep _ off).trans (h.blank v)
  have srcU : OutputsSlice u.mem j (vertices e A) :=
    Algebraic.Record.keepSlice src (fun i lo _ => keep i (fun m => by have := within i m; omega))
  have pre := load.within.seq copy
  obtain ⟨lo,hi,slot,next,lim,space,table⟩ := h.edges
  have tables : Boundary.Sources e (restricted e P A) a p q G.neighbor G.capacityAt w u :=
    ⟨(Frame.saved pre 0 (by rfl)).trans zero,(Frame.saved pre 1 (by rfl)).trans one,
      (fr.reg 5 (by decide)).trans dst,(fr.reg 9 (by decide)).trans dir,labels,
      ⟨lo,hi,slot,next,space,table.keep space (fun i _ lt => keep i (fun m => by
        have := within i m; omega))⟩⟩
  obtain ⟨v,scan,mem,total,z,stopV⟩ := measure_spec adj tables (by omega)
    ((Frame.saved pre 14 (by rfl)).trans cur) ((Frame.saved pre 2 (by rfl)).trans len) fit srcU
  have low := h.lower
  have read := exec_read (dst := 22) ((Frame.saved scan 0 (by decide)).trans tables.zero)
    ((congrFun mem 0).trans ((keep 0 (fun m => by have := within 0 m; omega)).trans h.ncell))
    (Nat.two_pow_pos w) (by simp [admissible]; omega)
  have rewind := exec_copy (s := v.set 22 (.inl n)) (dst := 3) (a := 14) (n := j)
    ((Frame.saved scan 14 (by decide)).trans ((Frame.saved pre 14 (by rfl)).trans cur))
    (by omega : j < 2^w)
  let y := (v.set 22 (.inl n)).set 3 (.inl j)
  obtain ⟨t,clear,reset,rest⟩ := SparseCopy.write_spec (s := y) (load := false) (e := e)
    (p := p) (j := j) (w := w) (value := fun _ => n) (xs := vertexOrder A) (fun _ => rfl)
    (fun _ => by omega) ((Frame.saved scan 5 (by decide)).trans tables.base)
    ((Frame.saved scan 1 (by decide)).trans tables.one) rfl
    (by rw [length]; exact stopV)
    (by omega) (by omega) (by change OutputsSlice v.mem _ _; rw [mem]; exact srcU)
  have size := G.induced_size A
  refine ⟨t,(load.within.seq (copy.seq (scan.seq (read.within.seq
    (rewind.within.seq clear))))).mono (by omega),?_,(rest.reg 8 (by decide)).trans total,
    (rest.reg 11 (by decide)).trans z⟩
  funext i
  by_cases touched : i ∈ SparseCopy.targets e p (vertexOrder A)
  · obtain ⟨x,hx,rfl⟩ := touched
    exact (reset x hx).trans (h.blank x).symm
  exact (rest.mem i touched).trans ((congrFun mem i).trans (keep i touched))

end GraphAlgorithms.Congestion.Network.Traversal

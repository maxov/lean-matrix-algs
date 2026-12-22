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

def scanLabels (write body : Block) : Block :=
  .seq loadWeight <| .seq write <| .seq body <|
  .seq (.op (.load 22 0)) <| .seq (.op (.copy 3 14)) (SparseCopy.write false)

def withLabels := scanLabels (SparseCopy.write true)

def ReadsBelow (e : V ≃ Fin n) (P : V → V) (a p : ℕ) (q : Buckets V (E ⊕ E))
    (G : Network V E) (A : Finset V) (w : ℕ) (s : D) :=
  ∀ d : D, (∀ i : Reg, i ∈ ([0,1,5,9] : List Reg) → d.regs i = s.regs i) →
    (∀ i < p+n, d.mem i = s.mem i) →
    Boundary.Sources e (restricted e P A) a p q G.neighbor G.capacityAt w d

def Fills (e : V ≃ Fin n) (P : V → V) (A R : Finset V) (p j r w : ℕ)
    (s : D) (write : Block) (setup : ℕ) :=
  ∀ d, Exec w loadWeight s d 8 → d.mem = s.mem →
      d.regs 3 = .inl j → d.regs 7 = .inl (j+A.card) → d.regs 5 = .inl p →
      d.regs 6 = .inl r →
      ∃ u, ExecWithin w write d u setup ∧
        (∀ v ∈ A, u.mem (p+(e v).val) = .inl (Boundary.key (restricted e P R v))) ∧
        Frame (M := real) {3,4,6,12,21,22,23} (SparseCopy.targets e p (vertexOrder A)) d u

omit [Fintype E] in
theorem WeightInput.scan {write body : Block} {R : Finset V} {setup cost dest count : ℕ}
    (h : WeightInput G e q a p w s)
    (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1) (base : s.regs 16 = .inl (r+n+n))
    (cur : s.regs 14 = .inl j) (len : s.regs 2 = .inl A.card) (sep : p+n ≤ r)
    (gap : r+n+n ≤ j) (fit : j+A.card < 2^w)
    (src : OutputsSlice s.mem j (vertices e A))
    (sub : R ⊆ A)
    (fill : Fills e P A R p j r w s write setup)
    (high : j+A.card ≤ dest) (Q : D → Prop)
    (run : ∀ u, ReadsBelow e P a p q G R w u → u.regs 14 = .inl j → u.regs 2 = .inl A.card →
      u.regs 15 = s.regs 15 → OutputsSlice u.mem j (vertices e A) →
      ∃ v, ExecWithin w body u v cost ∧ v.regs 7 = .inl (j+A.card) ∧ Kernel.Outside u v dest count ∧ Q v)
    (fixed : ([0,1,5,14] : List Reg).all fun i =>
      body.ops.all fun op => decide (Frame.destination op ≠ some i)) :
    ∃ t, ExecWithin w (scanLabels write body) s t (cost+setup+8*A.card+12) ∧ Kernel.Outside s t dest count ∧
      ∃ v, Q v ∧ t.regs 8 = v.regs 8 ∧ t.regs 11 = v.regs 11 ∧ ∀ i, dest ≤ i → t.mem i = v.mem i := by
  have length := (vertexOrder_perm A).length_eq.trans (length_toList _)
  have within (i) (mem : i ∈ SparseCopy.targets e p (vertexOrder A)) : p ≤ i ∧ i < p+n := by
    obtain ⟨v,_,rfl⟩ := mem
    dsimp only
    omega
  obtain ⟨d,load,same,start,stop,dst,prev,dir⟩ := h.load zero one base cur len sep gap fit
  obtain ⟨u,copy,written,fr⟩ := fill d load same start stop dst prev
  have keep (i) (out : i ∉ SparseCopy.targets e p (vertexOrder A)) : u.mem i = s.mem i :=
    (fr.mem i out).trans (congrFun same _)
  have labels : Column u (fun v => p+(e v).val) (Sum.inl ∘ Boundary.key) (restricted e P R) := by
    intro v
    by_cases hv : v ∈ A
    · exact written v hv
    have no : v ∉ R := fun m => hv (sub m)
    have off : p+(e v).val ∉ SparseCopy.targets e p (vertexOrder A) := by
      rintro ⟨x,hx,eq⟩
      have : x = v := e.injective (Fin.ext (Nat.add_left_cancel eq))
      subst x
      exact hv (mem_toList.mp ((vertexOrder_perm A).mem_iff.mp hx))
    simpa [restricted,no,Boundary.key] using (keep _ off).trans (h.blank v)
  have srcU : OutputsSlice u.mem j (vertices e A) :=
    Algebraic.Record.keepSlice src (fun i lo _ => keep i (fun m => by have := within i m; omega))
  have stable (i : Reg) (hi : i ∉ ({3,4,6,12,21,22,23} : Set Reg))
      (ok : loadWeight.ops.all (fun op => decide (Frame.destination op ≠ some i))) :=
    (fr.reg i hi).trans (Frame.saved load.within i ok)
  obtain ⟨lo,hi,slot,next,lim,space,table⟩ := h.edges
  have below : ReadsBelow e P a p q G R w u := by
    intro d regs safe
    exact ⟨(regs 0 (by decide)).trans ((stable 0 (by decide) (by decide)).trans zero),
      (regs 1 (by decide)).trans ((stable 1 (by decide) (by decide)).trans one),
      (regs 5 (by decide)).trans ((fr.reg 5 (by decide)).trans dst),
      (regs 9 (by decide)).trans ((fr.reg 9 (by decide)).trans dir),
      labels.keep (fun v => safe _ (by omega)),
      ⟨lo,hi,slot,next,space,table.keep space (fun i _ lt => (safe i (by omega)).trans
        (keep i (fun m => by have := within i m; omega)))⟩⟩
  have tables := below u (fun _ _ => rfl) (fun _ _ => rfl)
  obtain ⟨v,scan,stopV,mem,post⟩ := run u below
    ((stable 14 (by decide) (by decide)).trans cur) ((stable 2 (by decide) (by decide)).trans len)
    (stable 15 (by decide) (by decide)) srcU
  have save := Frame.savedList scan _ fixed
  have low := h.lower
  have read := exec_read (dst := 22) ((save 0 (by decide)).trans tables.zero)
    ((mem 0 (by omega)).trans ((keep 0 (fun m => by have := within 0 m; omega)).trans h.ncell))
    (Nat.two_pow_pos w) (by simp [admissible]; omega)
  have rewind := exec_copy (s := v.set 22 (.inl n)) (dst := 3) (a := 14) (n := j)
    ((save 14 (by decide)).trans ((stable 14 (by decide) (by decide)).trans cur))
    (by omega : j < 2^w)
  let y := (v.set 22 (.inl n)).set 3 (.inl j)
  obtain ⟨t,clear,reset,rest⟩ := SparseCopy.write_spec (s := y) (load := false) (e := e)
    (p := p) (j := j) (w := w) (value := fun _ => n) (xs := vertexOrder A) (fun _ => rfl)
    (fun _ => by omega) ((save 5 (by decide)).trans tables.base)
    ((save 1 (by decide)).trans tables.one) rfl
    (by rw [length]; exact stopV)
    (by omega) (by omega) (by
      apply Algebraic.Record.keepSlice (other := v.mem) srcU
      intro i _ hi
      rw [vertices_length] at hi
      exact mem i (.inl (by omega)))
  have lowMem (i) (hi : dest ≤ i) : t.mem i = v.mem i :=
    rest.mem i (fun hm => by have := within i hm; omega)
  refine ⟨t,(load.within.seq (copy.seq (scan.seq (read.within.seq
    (rewind.within.seq clear))))).mono (by omega),?_,v,post,
    rest.reg 8 (by decide),rest.reg 11 (by decide),lowMem⟩
  intro i hi
  by_cases touched : i ∈ SparseCopy.targets e p (vertexOrder A)
  · obtain ⟨x,hx,rfl⟩ := touched
    exact (reset x hx).trans (h.blank x).symm
  exact (rest.mem i touched).trans ((mem i hi).trans (keep i touched))

omit [Fintype E] in
theorem WeightInput.visit {body : Block} {cost dest count : ℕ} (h : WeightInput G e q a p w s)
    (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1) (base : s.regs 16 = .inl (r+n+n))
    (cur : s.regs 14 = .inl j) (len : s.regs 2 = .inl A.card) (sep : p+n ≤ r)
    (gap : r+n+n ≤ j) (fit : j+A.card < 2^w)
    (row : OutputsSlice s.mem r (Refinement.row e P)) (src : OutputsSlice s.mem j (vertices e A))
    (high : j+A.card ≤ dest) (Q : D → Prop)
    (run : ∀ u, ReadsBelow e P a p q G A w u → u.regs 14 = .inl j → u.regs 2 = .inl A.card →
      u.regs 15 = s.regs 15 → OutputsSlice u.mem j (vertices e A) →
      ∃ v, ExecWithin w body u v cost ∧ v.regs 7 = .inl (j+A.card) ∧ Kernel.Outside u v dest count ∧ Q v)
    (fixed : ([0,1,5,14] : List Reg).all fun i =>
      body.ops.all fun op => decide (Frame.destination op ≠ some i)) :
    ∃ t, ExecWithin w (withLabels body) s t (cost+16*A.card+14) ∧ Kernel.Outside s t dest count ∧
      ∃ v, Q v ∧ t.regs 8 = v.regs 8 ∧ t.regs 11 = v.regs 11 ∧ ∀ i, dest ≤ i → t.mem i = v.mem i := by
  have length := (vertexOrder_perm A).length_eq.trans (length_toList _)
  have fill : Fills e P A A p j r w s (SparseCopy.write true) (A.card*8+2) := by
    intro d load same start stop dst prev
    have provided : SparseCopy.Provided true e p w (fun v => (e (P v)).val) d := by
      refine ⟨r,prev,sep,by omega,?_⟩
      exact fun v => (congrFun same _).trans (row_column row v)
    have stay (i : Reg) (ok : loadWeight.ops.all (fun op => decide (Frame.destination op ≠ some i))) :=
      Frame.saved load.within i ok
    obtain ⟨u,copy,written,fr⟩ := SparseCopy.write_spec (xs := vertexOrder A) provided
      (fun v => (e (P v)).isLt.trans (by omega)) dst ((stay 1 (by decide)).trans one)
      start (by rw [length]; exact stop) (by omega) (by omega) (by rw [same]; exact src)
    rw [length] at copy
    refine ⟨u,copy,?_,fr.mono (by intro i; simp; tauto) le_rfl⟩
    intro v hv
    simpa [restricted,hv,Boundary.key] using written v ((vertexOrder_perm A).mem_iff.mpr
      (mem_toList.mpr hv))
  rw [show cost+16*A.card+14 = cost+(A.card*8+2)+8*A.card+12 by omega]
  exact h.scan zero one base cur len sep gap fit src (Subset.refl A) fill high Q run fixed

end GraphAlgorithms.Congestion.Network.Traversal

import Algorithms.Graph.DynamicForest.PathQueries
import Algorithms.Graph.Congestion.EngineFinish

/-! A fixed RAM program for signed matching extraction. The input encodes the flow and balances. The result is a length-prefixed sparse list. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : State} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]
variable [Fintype E] {bals targets : V → ℝ}
variable {vertices : V ↪ Fin (Fintype.card V)} {edges : E ↪ Fin (Fintype.card E)}
variable [DecidableEq V]

theorem pc_fit (V E : Type) [Fintype V] [Fintype E] : program.size < 2^width V E := by
  rw [program_size]
  exact lt_of_lt_of_le (by decide : 98904 < 2^18)
    (Nat.pow_le_pow_right (by decide) (by unfold width; omega))

omit [Fintype E] [DecidableEq V] in
theorem result_valid (space : Space w b l) {zs : List (Shipment V)}
    (fit : l.output + 3*zs.length < 2^w) :
    RAMLib.Algebraic.Record.Valid w (result l zs) := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl|m
  · exact decide_eq_true (by omega)
  obtain ⟨e,_,hit⟩ := List.mem_flatMap.mp m
  simp only [cells,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · exact decide_eq_true (space.bound _)
  · exact decide_eq_true (space.bound _)
  rfl

theorem run_input (vertices : V ↪ Fin (Fintype.card V)) (edges : E ↪ Fin (Fintype.card E))
    (le : ∀ v, bals v - targets v ≤ G.net f v)
    (hb : ∀ v, 0 ≤ bals v) (hr : ∀ v, 0 ≤ targets v)
    {loader : Code real 65} {x s : Full} {m : ℕ}
    (start : ExecWithin (width V E) loader x s m)
    (ready : Ready G (width V E) (pathWidth V) (layout (pathWidth V) vertices edges)
      (G.startEngine bals targets f) (Index.init (fun _ => 0)) (part s)
      (layout (pathWidth V) vertices edges).output)
    (ptr : s.regs 64 = .inl ((layout (pathWidth V) vertices edges).output-1)) :
    let l := layout (pathWidth V) vertices edges
    let z := G.fastExtract bals targets f
    ∃ u, ExecWithin (width V E) (withLoader loader) x u
      (time (pathWidth V) z.charge z.splices + m + 4) ∧ u.regs 64 = .inl (l.output-1) ∧
      OutputsSlice u.mem (l.output-1) (result l z.entries) := by
  let l := layout (pathWidth V) vertices edges
  let z := G.fastExtract bals targets f
  have h := ready.space
  obtain ⟨r,bd0,boot⟩ := start
  have fit := room vertices edges
  change l.output + _ + _ < 2^width V E at fit
  change Space _ _ l at h
  have work := h.work
  have cut := h.cuts
  have count := credit_size bals targets f
  obtain ⟨t,out⟩ := extract_spec ready (startEngine_spec le hb hr) (credit bals targets f ∅)
    le_rfl (by change l.output + _ < _; omega)
  change Complete (width V E) (pathWidth V) l l.output (part s) t z at out
  obtain ⟨n,bd,run⟩ := out.run
  obtain ⟨state,ex,eq,keep⟩ := RAMLib.Registers.invoke (by decide : 64 ≤ 65) (x := s) run
  subst t
  obtain ⟨_,charged,len,_⟩ := fastExtract_spec le hb hr
  have num : z.entries.length ≤ 3*(Fintype.card V+Fintype.card E) := len.trans (charged.trans count)
  have upper : l.output + 3*z.entries.length < 2^width V E := by omega
  obtain ⟨u,done,ret,answer⟩ := finish_spec (l := l) (s := state) (xs := z.entries)
    ((keep 64 (by decide)).trans ptr) out.endAt out.result (by omega) upper (by omega)
  have all : Exec (width V E) (withLoader loader) x u (r+(n+4)) :=
    boot.seq (ex.seq done)
  exact ⟨u,⟨_,by change _ ≤ time (pathWidth V) z.charge z.splices + m + 4; omega,all⟩,ret,answer⟩

theorem halt_result (vertices : V ↪ Fin (Fintype.card V)) (edges : E ↪ Fin (Fintype.card E))
    (le : ∀ v, bals v - targets v ≤ G.net f v)
    (hb : ∀ v, 0 ≤ bals v) (hr : ∀ v, 0 ≤ targets v)
    {loader : Code real 65} {x u : Full} {m : ℕ}
    (pc : (withLoader loader).size < 2^width V E)
    (run : ExecWithin (width V E) (withLoader loader) x u m)
    (ret : u.regs 64 = .inl ((layout (pathWidth V) vertices edges).output-1))
    (answer : OutputsSlice u.mem ((layout (pathWidth V) vertices edges).output-1)
      (result (layout (pathWidth V) vertices edges) (G.fastExtract bals targets f).entries)) :
    let l := layout (pathWidth V) vertices edges
    let z := G.fastExtract bals targets f
    ∃ j, ExecutesSlice (width V E) ((withLoader loader).program 64)
      ⟨0,x⟩ (result l z.entries) j ∧ j ≤ m+1 := by
  let l := layout (pathWidth V) vertices edges
  let z := G.fastExtract bals targets f
  obtain ⟨j,cost,all⟩ := run
  have h : Space (width V E) (pathWidth V) l := space vertices edges
  have fit := room vertices edges
  change l.output + _ + _ < 2^width V E at fit
  have work := h.work
  have cut := h.cuts
  obtain ⟨_,charged,len,_⟩ := fastExtract_spec le hb hr
  have num : z.entries.length ≤ 3*(Fintype.card V+Fintype.card E) :=
    len.trans (charged.trans (credit_size ..))
  have upper : l.output + 3*z.entries.length < 2^width V E := by omega
  have halt := executesSlice_program all 64 pc ret (by change l.output-1 < _; omega)
    (by simp only [result,List.length_cons,shipments_length]
        change l.output-1+(3*z.entries.length+1) ≤ _; omega)
    answer (result_valid h upper)
  exact ⟨_,halt,by omega⟩

theorem from_input (vertices : V ↪ Fin (Fintype.card V)) (edges : E ↪ Fin (Fintype.card E))
    (le : ∀ v, bals v - targets v ≤ G.net f v)
    (hb : ∀ v, 0 ≤ bals v) (hr : ∀ v, 0 ≤ targets v)
    {loader : Code real 65} {x s : Full} {m : ℕ}
    (pc : (withLoader loader).size < 2^width V E)
    (start : ExecWithin (width V E) loader x s m)
    (ready : Ready G (width V E) (pathWidth V) (layout (pathWidth V) vertices edges)
      (G.startEngine bals targets f) (Index.init (fun _ => 0)) (part s)
      (layout (pathWidth V) vertices edges).output)
    (ptr : s.regs 64 = .inl ((layout (pathWidth V) vertices edges).output-1)) :
    let l := layout (pathWidth V) vertices edges
    let z := G.fastExtract bals targets f
    ∃ j, ExecutesSlice (width V E) ((withLoader loader).program 64)
      ⟨0,x⟩ (result l z.entries) j ∧ j ≤ time (pathWidth V) z.charge z.splices + m + 5 := by
  let l := layout (pathWidth V) vertices edges
  let z := G.fastExtract bals targets f
  obtain ⟨u,e,ret,answer⟩ := run_input vertices edges le hb hr start ready ptr
  exact halt_result vertices edges le hb hr pc e ret answer

theorem program_spec (vertices : V ↪ Fin (Fintype.card V)) (edges : E ↪ Fin (Fintype.card E))
    (le : ∀ v, bals v - targets v ≤ G.net f v)
    (hb : ∀ v, 0 ≤ bals v) (hr : ∀ v, 0 ≤ targets v) :
    let l := layout (pathWidth V) vertices edges
    let z := G.fastExtract bals targets f
    ∃ j, ExecutesSlice (width V E) (program.program 64)
      (entry G l (pathWidth V) bals targets f) (result l z.entries) j ∧
      j ≤ time (pathWidth V) z.charge z.splices + 38 := by
  let l := layout (pathWidth V) vertices edges
  let z := G.fastExtract bals targets f
  have h : Space (width V E) (pathWidth V) l := space vertices edges
  have wide : 2*pathWidth V+10 ≤ width V E := by
    have := width_bound V E
    unfold width; omega
  have fit := room vertices edges
  change l.output + _ + _ < 2^width V E at fit
  have work := h.work
  have cut := h.cuts
  have pc := pc_fit V E
  obtain ⟨s,boot,ready,ptr⟩ := loadInput_spec G bals targets f vertices edges (pathWidth_size V)
    wide h (by change l.scratch + 14 < _; omega)
  obtain ⟨j,ex,bd⟩ := from_input vertices edges le hb hr pc boot.within ready ptr
  exact ⟨j,ex,bd⟩

end GraphAlgorithms.Congestion.Network.Extractor

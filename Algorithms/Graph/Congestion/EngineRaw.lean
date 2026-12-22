import Algorithms.Graph.Congestion.EngineSparse

/-! Execute the three input scans and the whole signed extraction through halt. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : Full} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]
variable [Fintype E] {bals targets : V → ℝ}
variable {vertices : V ↪ Fin (Fintype.card V)} {edges : E ↪ Fin (Fintype.card E)}
variable [DecidableEq V]

def sparseProgram := withLoader loadSparse

def sparseCost (G : Network V E) (bals targets : V → ℝ) (f : E → ℝ) :=
  let z := G.fastExtract bals targets f
  time (pathWidth V) z.charge z.splices + 44 + fillCost bals targets f

theorem sparse_resident {x : Full} (vertices : V ↪ Fin (Fintype.card V)) (edges : E ↪ Fin (Fintype.card E))
    (le : ∀ v, bals v - targets v ≤ G.net f v)
    (hb : ∀ v, 0 ≤ bals v) (hr : ∀ v, 0 ≤ targets v)
    (resident : SparseInput G (layout (pathWidth V) vertices edges) (pathWidth V)
      bals targets f x) :
    let l := layout (pathWidth V) vertices edges
    let z := G.fastExtract bals targets f
    ∃ u, ExecWithin (width V E) sparseProgram x u (sparseCost G bals targets f - 1) ∧
      u.regs 64 = .inl (l.output-1) ∧ OutputsSlice u.mem (l.output-1) (result l z.entries) := by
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
  have len := record_count G l bals targets f
  obtain ⟨s,boot,ready,ptr⟩ := loadSparse_resident G bals targets f vertices edges wide h
    (by change l.scratch+17+(recordsIn G l bals targets f).length < _; omega) resident
  obtain ⟨u,e,ret,out⟩ := run_input vertices edges le hb hr boot ready ptr
  exact ⟨u,e.mono (by unfold sparseCost; dsimp only; omega),ret,out⟩

theorem sparse_spec (vertices : V ↪ Fin (Fintype.card V)) (edges : E ↪ Fin (Fintype.card E))
    (le : ∀ v, bals v - targets v ≤ G.net f v)
    (hb : ∀ v, 0 ≤ bals v) (hr : ∀ v, 0 ≤ targets v) :
    let l := layout (pathWidth V) vertices edges
    let z := G.fastExtract bals targets f
    ∃ j, ExecutesSlice (width V E) (sparseProgram.program 64)
      (sparseEntry G l (pathWidth V) bals targets f) (result l z.entries) j ∧
      j ≤ time (pathWidth V) z.charge z.splices + 44 + fillCost bals targets f := by
  let l := layout (pathWidth V) vertices edges
  let z := G.fastExtract bals targets f
  have h : Space (width V E) (pathWidth V) l := space vertices edges
  have pc : sparseProgram.size < 2^width V E :=
    lt_of_lt_of_le (by decide : sparseProgram.size < 2^18)
      (Nat.pow_le_pow_right (by decide) (by unfold width; omega))
  obtain ⟨u,run,ret,out⟩ := sparse_resident
    (x := (sparseEntry G l (pathWidth V) bals targets f).data) vertices edges le hb hr
    (Header.resident (h.start.2.1.trans_le h.start.1))
  obtain ⟨j,ex,bd⟩ := halt_result vertices edges le hb hr pc run ret out
  unfold sparseCost at bd
  dsimp only at bd
  exact ⟨j,ex,by omega⟩

omit [DecidableEq V] in
theorem sparse_time {n d j k : ℕ} (pos : 1 ≤ k) (size : b ≤ k)
    (count : d ≤ 3*n) (splices : j ≤ d*(4*(1+3*b))) (inputs : pending bals targets f ≤ 2*n) :
    time b d j + 44 + fillCost bals targets f ≤ 54 + 61664*n*k^3 := by
  have bd := time_bound pos size count splices
  have charges : fillCost bals targets f ≤ 8 + 44*n := by
    unfold pending at inputs
    unfold fillCost
    omega
  have scale := Nat.le_mul_of_pos_right n (Nat.one_le_pow 3 k pos)
  rw [mul_assoc 61620] at bd
  rw [mul_assoc 61664]
  omega

theorem sparse_program (vertices : V ↪ Fin (Fintype.card V)) (edges : E ↪ Fin (Fintype.card E))
    (le : ∀ v, bals v - targets v ≤ G.net f v)
    (hb : ∀ v, 0 ≤ bals v) (hr : ∀ v, 0 ≤ targets v) :
    let n := Fintype.card V + Fintype.card E
    let l := layout (pathWidth V) vertices edges
    let z := G.fastExtract bals targets f
    G.Extraction bals targets f ∅ z.matrix z.charge ∧
    z.entries.length ≤ pending bals targets f ∧
    ∃ j, ExecutesSlice (width V E) (sparseProgram.program 64)
      (sparseEntry G l (pathWidth V) bals targets f) (result l z.entries) j ∧
      j ≤ 54 + 61664*n*(1+Nat.log2 n)^3 := by
  obtain ⟨run,charge,_,splices⟩ := fastExtract_spec le hb hr
  obtain ⟨j,halt,cost⟩ := sparse_spec vertices edges le hb hr
  refine ⟨run,fast_entries le hb hr,j,halt,cost.trans (sparse_time
    (by omega) (width_bound V E) (charge.trans (credit_size ..)) splices ?_)⟩
  have := Finset.card_le_univ (live f)
  have := Finset.card_le_univ (live bals)
  have := Finset.card_le_univ (live targets)
  unfold pending; omega

end GraphAlgorithms.Congestion.Network.Extractor

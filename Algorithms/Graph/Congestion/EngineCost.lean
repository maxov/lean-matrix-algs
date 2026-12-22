import Algorithms.Graph.Congestion.EngineProgram

/-! Pay for the entire program by initial supply, absorption and nonzero edges. The logarithm also covers empty inputs. -/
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

def bound (n : ℕ) := 40 + 61620*n*(1+Nat.log2 n)^3

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem time_bound {n d j k : ℕ} (pos : 1 ≤ k) (size : b ≤ k)
    (count : d ≤ 3*n) (splices : j ≤ d*(4*(1+3*b))) :
    time b d j+38 ≤ 40+61620*n*k^3 := by
  have sq : k ≤ k^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ pos
  have small : b^2 ≤ k^2 := Nat.pow_le_pow_left size _
  have charge : allowance b + 26 ≤ 2380*k^2 := by
    unfold allowance PathStore.adjustCost
    omega
  have splice : Machine.stepCost b + 2 ≤ 1135*k^2 := by
    unfold Machine.stepCost PathStore.spliceCost
    omega
  have num : j ≤ 48*n*k := calc
    _ ≤ d*(4*(1+3*b)) := splices
    _ ≤ 3*n*(4*(4*k)) := Nat.mul_le_mul count (Nat.mul_le_mul_left _ (by omega))
    _ = 48*n*k := by ring
  have base : d ≤ 3*n*k := count.trans (Nat.le_mul_of_pos_right _ pos)
  unfold time
  calc
    _ ≤ 2+2380*k^2*(3*n*k)+1135*k^2*(48*n*k)+38 := by gcongr
    _ = 40+61620*n*k^3 := by ring

theorem extract_program (vertices : V ↪ Fin (Fintype.card V)) (edges : E ↪ Fin (Fintype.card E))
    (le : ∀ v, bals v - targets v ≤ G.net f v)
    (hb : ∀ v, 0 ≤ bals v) (hr : ∀ v, 0 ≤ targets v) :
    let l := layout (pathWidth V) vertices edges
    let z := G.fastExtract bals targets f
    G.Extraction bals targets f ∅ z.matrix z.charge ∧
    z.entries.length ≤ pending bals targets f ∧
    ∃ j, ExecutesSlice (width V E) (program.program 64)
      (entry G l (pathWidth V) bals targets f) (result l z.entries) j ∧
      j ≤ bound (Fintype.card V + Fintype.card E) := by
  obtain ⟨run,charge,_,splices⟩ := fastExtract_spec le hb hr
  obtain ⟨j,halt,cost⟩ := program_spec vertices edges le hb hr
  exact ⟨run,fast_entries le hb hr,j,halt,cost.trans (time_bound
    (by omega) (width_bound V E) (charge.trans (credit_size ..)) splices)⟩

end GraphAlgorithms.Congestion.Network.Extractor

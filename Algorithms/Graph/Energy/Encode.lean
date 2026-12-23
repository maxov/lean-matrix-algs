import Algorithms.Graph.Energy.Scan
import Algorithms.Matrix.Indexed.Encode
import Algorithms.Machine.Record.Interleave

/-! Build the interleaved energy input from three edge columns and a
vertex column. The writer leaves the cursor ready for additional fields. -/
noncomputable section
namespace GraphAlgorithms.EnergyInput
open MatrixAlgorithms Kernel Encode RAMLib RAMLib.Algebraic Record.Prefix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {w lo hi r c a p : ℕ} {s : D} {u : EnergyInput}

def write (n m r c a p : ℕ) : Code real 7 :=
  .seq (.seq (word m) (interleave m r c a)) (column p n)

theorem write_spec (wide : hi < 2^w) (space : lo ≤ hi) (hr : r+u.m ≤ lo)
    (hc : c+u.m ≤ lo) (ha : a+u.m ≤ lo) (hp : p+u.n ≤ lo)
    (rows : Indices s r u.graph.src) (cols : Indices s c u.graph.dst)
    (weights : Holds s a u.graph.weight) (values : Holds s p u.x) :
    Writes (localData s) w lo hi (write u.n u.m r c a p) u.cells (20*u.m+7*u.n+16) := by
  have edges := interleave_spec (s := localData s) (x := fun i => .inl (u.graph.src i).val)
    (y := fun i => .inl (u.graph.dst i).val) (z := fun i => .inr (u.graph.weight i))
    wide space hr hc ha rows cols weights (by
      intro i v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl
      · exact decide_eq_true ((u.graph.src i).isLt.trans (by omega))
      · exact decide_eq_true ((u.graph.dst i).isLt.trans (by omega))
      rfl)
  have go := ((word_spec wide (by omega : u.m < 2^w)).seq edges).seq
    (Encode.vector wide space hp values)
  rw [show 20*u.m+7*u.n+16 = 3+(20*u.m+4)+(3+(7*u.n+6)) by omega]
  rw [cells,raw,encProd_encode]
  change Writes _ _ _ _ _ (((encList triple).encode u.edges) ++ vectorEnc.encode (List.ofFn u.x)) _
  rw [encList_encode,EnergyInput.edges,List.length_ofFn,List.ofFn_eq_map,List.flatMap_map]
  exact go

end GraphAlgorithms.EnergyInput

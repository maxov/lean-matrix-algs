import Algorithms.Cut.Uniform.SparseTests.Owners.Incumbent
import Algorithms.Cut.Uniform.Routing.PackRows
import Algorithms.Cut.Uniform.SparseTests.Pricing.First
import Algorithms.Cut.Uniform.SparseTests.Theory.Reindex
import Algorithms.Graph.Congestion.Theory.Graph
import Algorithms.Graph.FairFlow.Pipeline

/-! The deterministic suffix of the online hierarchy. The histogram
uses a temporary buffer above the rows and the packing area. -/
noncomputable section
namespace UniformCut.RAM.Hierarchy
open GraphAlgorithms MatrixAlgorithms Routing.Partitions SparseTests RAMLib RAMLib.Registers
open RAMLib.Online.Flat Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m w : ℕ} (G : GraphAlgorithms.Graph n m)
    (H : Congestion.Network (Fin n) (Fin m))
local notation "N" => Fintype.card (Fin n)
local notation "M" => Fintype.card (Fin m)
local notation "K" => H.autoBits+1
local notation "B" => H.hierarchyBase

def scratch := max (B+(K)*N) (Owners.ceiling N M (K))
def bufferEnd := scratch H + (K)*N

def pack (a : ℕ) := rename (localReg 1) <| .seq (packRows N M (K) B (scratch H) (a+n))
  (.seq (Owners.choose N M (K) (a+n+COO.width m))
    (Pricing.first N M (K) (a+n+COO.width m)))

def setupTime (n m k : ℕ) :=
  packTime n m k + (Owners.chooseTime n m k + Pricing.firstTime n m k)

def storedClip (t : ℝ) : Vec (M) := fun i =>
  Clipping.clip (List.finRange n) (List.finRange m) t G.weight ((Fintype.equivFin (Fin m)).symm i)

def storedTests (ps : List (Fin n → Fin n)) (i : Fin (countTests ps)) :=
  Reindex.side (Fintype.equivFin (Fin n))
    (sideAt ps (show Fintype.card (Fin n) = (List.finRange n).length by simp) i)

def Packed (w : ℕ) (t : ℝ) (p : ℕ) (ps : List (Fin n → Fin n)) (y : Exit 25) :=
  let a := Owners.input G.network.indexed (physical ps)
  let quality := Congestion.Network.qualityBound H.autoBits
    (Congestion.Network.confidence H.autoBits H.autoBits)
  ps.length = H.autoBits+1 ∧ H.Approximates ps quality ∧
    y.1 = y.2.regs 8 ∧ Pricing.FirstResult w (p+n+COO.width m) a
      (storedClip G t) (view (localReg 1) y.2) ∧
    Owners.Indicator a (storedTests ps) (view (localReg 1) y.2)

theorem pack_spec {t : ℝ} (hn : 2 ≤ n) {s : Data real 25} {a : ℕ} (ok : H.ApproxOutput (s.regs 6,s))
    (orig : OutputsSlice s.mem (a+n) G.network.rawCells)
    (clip : ∀ i, s.mem (a+n+COO.width m+i.val) = .inr (storedClip G t i))
    (safe : bufferEnd H ≤ a) (room : a+n+COO.width m+m < 2^w)
    (priceRoom : Pricing.upper N M (K) (a+n+COO.width m) < 2^w)
    (levels : H.autoBits+1+1 < 2^w) :
    ∃ u, ExecWithin w (pack H a) s u (setupTime N M (K)) ∧
      real.validMove w (u.regs 8) = true ∧ (∃ ps, Packed G H w t a ps (u.regs 8,u)) ∧
      ∀ j, a ≤ j → j < a+n+COO.width m+m → u.mem j = s.mem j := by
  obtain ⟨_,ps,rows,len,_,approx,_⟩ := ok
  have low : Owners.table M ≤ B := by
    unfold Owners.table Owners.fields Congestion.Network.hierarchyBase
      Congestion.Network.Traversal.rowsAt Congestion.Network.Incidences.limit
      Congestion.Network.Traversal.directory Congestion.Network.tableStart
      Congestion.Network.signBase COO.width COO.height COO.weights COO.columns
    omega
  have reserve : Owners.ceiling N M ps.length ≤ scratch H := by rw [len]; exact le_max_right ..
  have space : Space N M ps.length B (scratch H) (a+n) w := by
    rw [len]
    exact ⟨le_max_left .., low, (by unfold scratch Owners.ceiling; omega), safe.trans (Nat.le_add_right ..),
      by rw [Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega, levels⟩
  obtain ⟨d,run,out,keep⟩ := packRows_spec ps G.network.indexed (s := view (localReg 1) s)
    rows orig space
  have high : scratch H + ps.length*N ≤ a := by rw [len]; exact safe
  have bound : countTests ps ≤ ps.length*N := (Fintype.card_subtype_le _).trans_eq
    ((Fintype.card_congr (keyOrder ps)).trans (Fintype.card_fin _))
  have pos : 0 < countTests ps := by
    simpa only [List.length_finRange] using List.length_pos_iff.mpr
      (numbered_ne ps approx (by simpa using hn))
  have layout := (numbered_layout ps
    (show Fintype.card (Fin n) = (List.finRange n).length by simp)).reindex (Fintype.equivFin (Fin n))
  have data : Holds d (a+n+COO.width m) (storedClip G t) :=
    fun i => (keep _ (by omega)).trans (clip i)
  obtain ⟨e,select,packed,idx,mask,valid,rest⟩ := Owners.choose_spec out data layout
    (reserve.trans (by omega)) (by change a+n+COO.width m+M < 2^w; rw [Fintype.card_fin]; exact room)
    space.dim bound pos
  rw [← len] at priceRoom
  have data' : Holds e (a+n+COO.width m) (storedClip G t) :=
    fun i => (rest _ (reserve.trans (by omega))).trans (data i)
  obtain ⟨f,quote,result,idxEq,unchanged⟩ := Pricing.first_spec packed idx data'
    (space.packing.trans (by omega)) priceRoom bound
  have both : ExecWithin w (.seq (packRows N M ps.length B (scratch H) (a+n))
      (.seq (Owners.choose N M ps.length (a+n+COO.width m))
        (Pricing.first N M ps.length (a+n+COO.width m)))) (view (localReg 1) s) f
      (setupTime N M ps.length) := run.seq (select.seq quote)
  obtain ⟨u,go,eq,_⟩ := invokeWithin (x := s) (Nat.le_add_right 24 1) both
  change view (localReg 1) u = f at eq
  subst f
  rw [len] at go
  refine ⟨u,go,?_,⟨ps,len,approx,rfl,result,?_⟩,?_⟩
  · rw [show u.regs 8 = e.regs 8 from idxEq]
    exact valid
  · intro i hi j
    have hj : j.val < N := j.isLt
    have space := Owners.reserve N M ps.length (by omega)
    exact (unchanged _ (by
      change Owners.limit N M ps.length+j.val < a+n+COO.width m+M
      omega)).trans (mask i (idxEq.symm.trans hi) j)
  intro j hj lt
  exact (unchanged j (by change j < a+n+COO.width m+M; rwa [Fintype.card_fin])).trans
    ((rest j (reserve.trans (by omega))).trans (keep j (by omega)))

end UniformCut.RAM.Hierarchy

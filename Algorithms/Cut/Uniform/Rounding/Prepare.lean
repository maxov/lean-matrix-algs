import Algorithms.Cut.Uniform.Rounding.Pass
import Algorithms.Graph.Congestion.Theory.Graph
import Algorithms.Graph.FairFlow.Raw
import Algorithms.Machine.Algebraic.CopySlice

/-! Save the full original graph before reweighting it for the online
approximator. The copy and clipped array use a contiguous caller-owned
region, so they can be placed above the hierarchy workspace. -/
noncomputable section
namespace UniformCut.RAM.Capacity
open GraphAlgorithms MatrixAlgorithms MatrixAlgorithms.Kernel Sides
open RAMLib RAMLib.Algebraic Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m q w : ℕ} {s : D} {t : ℝ} {F : Side ℝ (List.finRange n)}

def backup : Tabulate 24 := ⟨3,12,1,21,9,8,by decide,by decide⟩

def prepare : Block :=
  .seq Edges.locateGraph <| .seq (backup.copy 0) <|
    .seq (.op (.alu .wordAdd 21 ![21,12])) pass

def prepareTime (n m : ℕ) := 15 + COO.width m * 7 + time n m

private def stable (i : Reg) : Prop := i ≠ 3 ∧ i ≠ 8 ∧ i ≠ 9
private instance (i : Reg) : Decidable (stable i) := by unfold stable; infer_instance

local notation "N" => Fintype.card (Fin n)
local notation "M" => Fintype.card (Fin m)

theorem prepare_spec (G : GraphAlgorithms.Graph n m)
    (cert : Clipping.Certificate (List.finRange n) (List.finRange m) G.src G.dst G.weight t F)
    (pos : 0 < n) (zero : s.regs 0 = .inl 0) (threshold : s.regs 20 = .inr t)
    (ptr : s.regs 21 = .inl q) (stored : OutputsSlice s.mem 0 G.network.rawCells)
    (hn : n < 2^w) (after : COO.width m ≤ q) (room : q+COO.width m+m < 2^w) :
    let H := Work.roundedNetwork G.src G.dst cert
    ∃ d, ExecWithin w prepare s d (prepareTime n m) ∧
      OutputsSlice d.mem 0 H.rawCells ∧ OutputsSlice d.mem q G.network.rawCells ∧
      Holds d (q+COO.width m) (Clipping.clip (List.finRange n) (List.finRange m) t G.weight ∘
        (Fintype.equivFin (Fin m)).symm) ∧ d.regs 0 = .inl 0 ∧
      ∀ i, (COO.width m ≤ i ∧ i < q) ∨ q+COO.width m+m ≤ i → d.mem i = s.mem i := by
  intro H
  have nv : N = n := Fintype.card_fin _
  have ne : M = m := Fintype.card_fin _
  have wide : COO.width M < 2^w := by rw [ne]; omega
  have size : G.network.rawCells.length = COO.width M := G.network.rawCells_length
  have fit : N < 2^w := nv.trans_lt hn
  have safe : COO.width M ≤ q := by rwa [ne]
  have space : q+COO.width M+M < 2^w := by rwa [ne]
  obtain ⟨a,start,h,_,_,mem⟩ := Edges.locateGraph_spec (G := G.network.indexed) zero stored fit wide
  have save := (Frame.saved start.within 21 (by decide)).trans ptr
  obtain ⟨b,copy,_,out,regs,rest⟩ := backup.copySlice stable (src := 0)
    (by decide) (by decide) (by decide) (by decide) h.one h.w save h.zero wide
    (by omega) (by omega) (.inl (by omega)) size (by rw [mem]; exact stored)
    (Edges.graph_fits G.network.indexed fit wide.le).2
  have set := exec_wordAdd (dst := 21) ((regs 21 (by decide)).trans save)
    ((regs 12 (by decide)).trans h.w) (by omega : q+COO.width M < 2^w)
  let c := b.set 21 (.inl (q+COO.width M))
  have tr := (regs 20 (by decide)).trans ((Frame.saved start.within 20 (by decide)).trans threshold)
  have old (i) (hi : i < q ∨ q+COO.width M ≤ i) : c.mem i = s.mem i :=
    (rest i hi).trans (congrFun mem i)
  have data : OutputsSlice c.mem 0 G.network.rawCells := by
    apply Record.keepSlice stored
    intro i _ hi
    rw [size,zero_add] at hi
    exact old i (.inl (hi.trans_le safe))
  obtain ⟨d,run,rounded,clip,z,_,fr⟩ := pass_spec (s := c) (G := G.network.indexed) (H := H.indexed)
    cert (Fintype.equivFin (Fin m)).symm (by simp) (by simp) (by omega)
    rfl rfl rfl rfl ((regs 0 (by decide)).trans h.zero) tr rfl data fit wide (by omega) space.le
  rw [← show COO.width M = COO.width m by rw [ne]]
  refine ⟨d,(start.within.seq (copy.within.seq (set.within.seq run))).mono ?_,rounded,?_,clip,z,?_⟩
  · rw [prepareTime,nv,ne]
    omega
  · apply Record.keepSlice out
    intro i hi he
    rw [size] at he
    exact fr i (.inr (by unfold COO.width at safe; omega)) (.inl he)
  intro i hi
  exact (fr i (.inr (by unfold COO.width at *; omega)) (by omega)).trans (old i (by omega))

end UniformCut.RAM.Capacity

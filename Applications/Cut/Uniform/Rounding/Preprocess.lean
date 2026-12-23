import Applications.Cut.Uniform.Rounding.Prepare
import Applications.Cut.Uniform.Rounding.Theory.Bottleneck
import Algorithms.Graph.Connectivity.Bottleneck

/-! From a raw weighted network to the three live inputs of the cut
algorithm. A saved region contains the fallback mask, original graph
and clipped weights. The rounded hierarchy input starts at zero. -/
noncomputable section
namespace UniformCut.RAM
open GraphAlgorithms MatrixAlgorithms MatrixAlgorithms.Kernel Sides RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open GraphAlgorithms.Congestion.Network (firstVertex bottleneckCode bottleneckTime)
variable {n m : ℕ} (G : GraphAlgorithms.Graph n m)
local notation "vs" => List.finRange n
local notation "es" => List.finRange m

def preprocessAt : Block := .seq bottleneckCode Capacity.prepare

def preprocessTime (n m : ℕ) := bottleneckTime n m + Capacity.prepareTime n m

def savedEnd (q n m : ℕ) := q+n+COO.width m+m

structure Prepared (q : ℕ) {t : ℝ} {F : Side ℝ vs}
    (cert : Clipping.Certificate vs es G.src G.dst G.weight t F) (d : D) : Prop where
  zero : d.regs 0 = .inl 0
  rounded : OutputsSlice d.mem 0 (Work.roundedNetwork G.src G.dst cert).rawCells
  fallback : Holds d q (Cut.indicator F.val.toFinset ∘ (Fintype.equivFin (Fin n)).symm)
  original : OutputsSlice d.mem (q+n) G.network.rawCells
  clipped : Holds d (q+n+COO.width m) (Clipping.clip vs es t G.weight ∘ (Fintype.equivFin (Fin m)).symm)

theorem preprocessAt_spec (hn : 2 ≤ n) (edges : ∀ e, G.src e ≠ G.dst e)
    (pos : ∀ e, 0 < G.weight e) (conn : Network.Connected es G.src G.dst) (density : m ≤ n^2) :
    ∃ (t : ℝ) (F : Side ℝ vs) (cert : Clipping.Certificate vs es G.src G.dst G.weight t F),
      ∀ {w q : ℕ} {s : D}, s.regs 0 = .inl 0 → s.regs 21 = .inl q →
        OutputsSlice s.mem 0 G.network.rawCells → COO.width m + Kruskal.space n m ≤ q →
        savedEnd q n m < 2^w →
        ∃ d, ExecWithin w preprocessAt s d (preprocessTime n m) ∧ Prepared G q cert d ∧
          ∀ i, savedEnd q n m ≤ i → d.mem i = s.mem i := by
  have large : 2 ≤ Fintype.card (Fin n) := by simpa
  let r := firstVertex large
  obtain ⟨valid,cert⟩ := threshold_certificate_at G r hn edges pos conn density
  refine ⟨_,_,cert,?_⟩
  intro w q s zero dest stored safe room
  unfold savedEnd at room
  obtain ⟨a,run,z,level,next,mask,old,rest⟩ := G.network.bottleneckCode_spec es
    List.mem_finRange large pos (fun P same => conn P (fun e _ => same e)) zero dest stored
    (by simpa only [Fintype.card_fin]) (by rw [Fintype.card_fin]; omega : q+Fintype.card (Fin n) < 2^w)
  rw [Fintype.card_fin] at next rest
  rw [Fintype.card_fin,Fintype.card_fin] at run
  obtain ⟨d,prep,rounded,orig,clip,zero',fr⟩ := Capacity.prepare_spec G cert (by omega)
    z level next old (by omega) (by omega) room
  refine ⟨d,run.seq prep,⟨zero',rounded,?_,orig,clip⟩,?_⟩
  · rw [side_toFinset]
    intro i
    have lt : i.val < n := by simpa only [Fintype.card_fin] using i.isLt
    exact (fr (q+i.val) (.inl (by omega))).trans (mask i)
  intro i hi
  unfold savedEnd at hi
  exact (fr i (.inr hi)).trans (rest i (by omega))

theorem preprocessTime_le (hn : 2 ≤ n) (density : m ≤ n^2) :
    preprocessTime n m ≤ 512*(n+m)*Work.bits n := by
  have B := Work.bits_two hn
  have x : Nat.log 2 n ≤ Work.bits n := by rw [Work.bits,Nat.log2_eq_log_two]; omega
  have y : Nat.log 2 m ≤ 2*Work.bits n := by
    by_cases h : m = 0
    · simp [h]
    apply (Nat.log_lt_of_lt_pow h _).le
    rw [mul_comm,pow_mul]
    exact density.trans_lt (Nat.pow_lt_pow_left (Work.width n) (by decide))
  rw [preprocessTime,bottleneckTime,Kruskal.time,Tournament.sort_bound]
  unfold Kruskal.scanTime UnionFind.unionTime UnionFind.componentTime UnionFind.findTime
    Capacity.prepareTime Capacity.time COO.width COO.height COO.weights COO.columns
  have a := Nat.mul_le_mul_left n x
  have b := Nat.mul_le_mul_left m x
  have c := Nat.mul_le_mul_left m y
  have f := Nat.mul_le_mul_left n B
  have g := Nat.mul_le_mul_left m B
  have l := Nat.mul_le_mul_right (Work.bits n) hn
  ring_nf at a b c f g l ⊢
  omega

end UniformCut.RAM

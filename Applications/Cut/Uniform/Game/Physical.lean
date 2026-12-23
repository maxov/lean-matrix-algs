import Applications.Cut.Uniform.Game.NumericalRisk
import Applications.Cut.Uniform.SparseTests.Theory.Reindex
import Algorithms.Graph.Congestion.Theory.Graph
import Algorithms.Graph.Congestion.Theory.Indexed

/-! Play the game directly on the stored graph. The physical board
retains the level and test numbering of the packed coordinates.
A cut expressed in this order has the original graph guarantee. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open GraphAlgorithms Sides CutCertificate
variable {n m : ℕ} {I L : Type} [DecidableEq I] (b : Board n m I L)
local notation "V" => Fintype.equivFin (Fin n)
local notation "E" => Fintype.equivFin (Fin m)
local notation "N" => Fintype.card (Fin n)
local notation "M" => Fintype.card (Fin m)
local notation "H" => b.G.network.indexed

theorem src (i) : (H).src (E i) = V (b.G.src i) := by
  simp [Congestion.Network.indexed,Congestion.Network.indexedBy,GraphAlgorithms.Graph.network]

theorem dst (i) : (H).dst (E i) = V (b.G.dst i) := by
  simp [Congestion.Network.indexed,Congestion.Network.indexedBy,GraphAlgorithms.Graph.network]

theorem weight (i) : (H).weight (E i) = b.G.weight i := by
  simp [Congestion.Network.indexed,Congestion.Network.indexedBy,GraphAlgorithms.Graph.network]

def physical : Board (N) (M) I L where
  G := H
  edges := by
    intro i
    obtain ⟨e,rfl⟩ := (E).surjective i
    rw [src,dst]
    exact (V).injective.ne (b.edges e)
  hn := by simpa using b.hn
  conn := Reindex.connected V E b.src b.dst b.conn
  t := b.t
  F := Reindex.side V b.F
  cert := Reindex.certificate V E b.src b.dst b.weight b.cert
  is := b.is
  test i := Reindex.side V (b.test i)
  ls := b.ls
  owner l j := b.owner l ((V).symm j)
  layout := b.layout.reindex V
  K := b.K
  lower := b.lower

theorem physical_clip (i) : clipped b.physical i = clipped b ((E).symm i) := by
  obtain ⟨i,rfl⟩ := (E).surjective i
  rw [Equiv.symm_apply_apply]
  exact Reindex.clipped V E b.weight b.t i

def Covered := ∀ S, Covers (List.finRange n)
  (Start.cut (List.finRange n) (List.finRange m) (clipped b) b.G.src b.G.dst S)
  (fun i => Start.cut (List.finRange n) (List.finRange m) (clipped b)
    b.G.src b.G.dst (b.test i)) b.K

theorem physical_covered (cov : b.Covered) : b.physical.Covered :=
  Reindex.covers V E b.src b.dst (Reindex.clipped V E b.weight b.t) cov

theorem original {S : Finset (Fin (N))} (ok : Approximation H S) :
    Approximation b.G (S.map (V).symm.toEmbedding) := by
  let T := RAM.side S ok.1
  let U := (Reindex.side V).symm T
  have acc := (accurate_iff H T).mpr (by simpa [T] using ok)
  have val : RealCut.Accurate (List.finRange n) (List.finRange m) b.G.src b.G.dst b.G.weight U :=
    Reindex.accurate V E b.src b.dst b.weight U (by simpa [U] using acc)
  have eq : U.val.toFinset = S.map (V).symm.toEmbedding := by
    change (T.val.map (V).symm).toFinset = _
    ext i
    simp [T,RAM.side,Equiv.symm_apply_eq]
  rw [← eq]
  exact (accurate_iff b.G U).mp val

open GraphAlgorithms.Elim Observed Work

structure Conditions (d : ℕ) : Prop where
  positive : ∀ e, 0 < b.G.weight e
  covered : b.Covered
  cap : limit (List.finRange m) b.is b.K ≤ 5*(bits n^d)^3

def PhysicalGuarantee (B : Incidence.Sampler) (d c w : ℕ) (loss : ℝ) :=
  Guarantee b.physical B d c w loss ∧ b.physical.Conditions d ∧
    ∀ S, Approximation (H) S → Approximation b.G (S.map (V).symm.toEmbedding)

theorem physical_controller {d : ℕ} (pos : ∀ e, 0 < b.G.weight e) (ne : b.is ≠ [])
    (cov : b.Covered) (hd : 1 ≤ d)
    (cap : limit (List.finRange m) b.is b.K ≤ 5*(bits n^d)^3)
    (B : Incidence.Sampler) (c w : ℕ)
    (wide : Wide n m (Adaptive.confidence n d c) (precision n d c) w) :
    ∃ loss, b.PhysicalGuarantee B d c w loss ∧ loss ≤ 3*((n:ℝ)^c)⁻¹ := by
  have positive : ∀ e, 0 < b.physical.G.weight e := by
    intro i
    obtain ⟨i,rfl⟩ := (E).surjective i
    exact (pos i).trans_eq (b.weight i).symm
  have lim : limit (List.finRange (M)) b.physical.is b.physical.K ≤ 5*(bits (N)^d)^3 := by
    change limit (List.finRange (M)) b.is b.K ≤ 5*(bits (N)^d)^3
    simpa only [limit,RealCut.rounds,RealCut.tests,List.length_append,List.length_map,List.length_finRange,Fintype.card_fin] using cap
  obtain ⟨loss,good⟩ := controller b.physical positive ne (b.physical_covered cov) hd lim B c w
    (by simpa only [Fintype.card_fin] using wide)
  refine ⟨loss,⟨good,⟨positive,b.physical_covered cov,lim⟩,fun _ h => b.original h⟩,?_⟩
  obtain ⟨_,_,_,h⟩ := good
  simpa only [Fintype.card_fin] using h

end UniformCut.RAM.Numerical.Board

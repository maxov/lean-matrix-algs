import Algorithms.Matrix.Workspace.Sparse
import Algorithms.Graph.FairFlow.Theory.OwnerPattern
import Algorithms.Matrix.Workspace.Boundary
import Algorithms.Matrix.Workspace.Gather
import Algorithms.Matrix.Workspace.Payload
import Algorithms.Graph.FairFlow.BuildEdges
import Algorithms.Matrix.Workspace.Window

/-! Fill the seed costs from owners and weighted endpoints. One gather supplies the denominators for a single shared signed test matrix. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Balance
open MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Order RAMLib RAMLib.Weights
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {T w a i N : ℕ} {s t : Machine}
  {d : V → ℝ} {f g : E → ℝ} {y : I × Bool → ℝ}
variable {u v : V} {S : Finset V} {r b : ℝ} {p : V → ℝ}

variable {δ : ℝ} {M L : ℕ}

open COO Indexed.Boundary
variable {J : Type} [Fintype J] {o : Layered C J}

def ownerCells (C : I → Finset V) (u : V) (o : Layered C J) :=
  (seedOwners o u).flatMap Indexed.Boundary.labels

def nz (C : I → Finset V) := Fintype.card ((j : I × Bool) × ↥(C j.1))

def Pattern (C : I → Finset V) (a : ℕ) (s : Machine) : Prop :=
  ∃ π : Equiv.Perm (Fin (nz C)),
    Packed a s 3 (triples ((unscaled C).retain π)) ∧
    Packed a s 8 (keys (costIndex C ∘ π))

structure Tables (G : Network V E) (C : I → Finset V) (o : Layered C J) (u : V)
    (a : ℕ) (s : Machine) : Prop where
  zero : get s 37 = .inr 0
  rowsAt : get s 63 = .inl (Fintype.card (Option I))
  size : Fintype.card (Option I)+1 < a
  edges : EdgeData G a s
  labels : Packed a s 1 (ownerCells C u o)
  edgeEnd : get s 47 = .inl (base a 6+(cells G.endpoints).length)
  layerEnd : get s 48 = .inl (base a 1+(ownerCells C u o).length)
  stepSize : get s 50 = .inl (Fintype.card V+1)
  count : get s 55 = .inl (nz C)
  right : get s 57 = .inl (base a 3+COO.weights (nz C))

def buildTests : Workspace.Program :=
  .seq buildEdges <|
  .seq (Workspace.freshBoundaries 0 6 1 47 48 50 63 37) <|
  .seq (Workspace.gather 55 0 8) <|
  divideWeights 55 57 8

structure Built (G : Network V E) (C : I → Finset V) (u : V) (a : ℕ) (s t : Machine) : Prop where
  tests : SparsePage a t 3 (G.balanceTable C)
  capacities : Stored a t 4 (COO.flatten G.cap)
  costs : Stored a t 0 (G.seedCosts C u)
  regs : get t = get s
  stable : PageRange a s t 0 9 17
  keep : ∀ (j : Page) {l}, j ∉ [3,0,8,6,4] →
    Packed a s j l → Packed a t j l

theorem buildTests_spec (ready : Workspace.Ready w a s) (h : Tables G C o u a s)
    (pattern : Pattern C a s) :
    ∃ t, ExecWithin w buildTests s t
      (G.testTime C (Fintype.card J+1)) ∧ Built G C u a s t := by
  obtain ⟨m,assemble,edges,cap,_,x,y⟩ := buildEdges_spec ready h.edges
  have pre := y.regs.trans x.regs
  have keep {i : Page} {l} (v : Packed a s i l) (left : i ≠ 6) (right : i ≠ 4) :
      Packed a m i l := y.packed (x.packed v left) right
  obtain ⟨v,compute,costs,e⟩ := Workspace.freshBoundaries_spec (i := 0) (es := G.endpoints)
    (ls := seedOwners o u) (ready.keep pre) (by decide) (by decide)
    ((congrFun pre _).trans h.rowsAt) ((congrFun pre _).trans h.zero) h.size edges
    (keep h.labels (by decide) (by decide)) ((congrFun pre _).trans h.edgeEnd)
    ((congrFun pre _).trans h.layerEnd) ((congrFun pre _).trans h.stepSize)
  have perm : (seedOwners o u).Perm (owners (costLayers C u o)) :=
    (costLayers C u o).ownerList_perm _ options_perm
  rw [output_perm perm,Network.boundaries] at costs
  obtain ⟨π,tests,index⟩ := pattern
  have regs := e.regs.trans pre
  obtain ⟨d,gather,divisors,f⟩ := Workspace.gather_spec (ready.keep regs) (by decide)
    ((congrFun regs _).trans h.count) costs
    (e.packed (keep index (by decide) (by decide)) (by decide))
  have g := f.regs.trans regs
  obtain ⟨t,right,test,r⟩ := divideWeights_spec (A := (unscaled C).retain π)
    (B := (G.balanceTable C).retain π)
    (ready.keep g) (by decide) ((congrFun g _).trans h.count) ((congrFun g _).trans h.right)
    (f.packed (e.packed (keep tests (by decide) (by decide)) (by decide)) (by decide))
    divisors rfl (funext fun i => congrFun (G.scale_entries C u) (π i))
  have region := PageRange.refl (a := a) s 0 9 17
  have stable := ((((region.write x (by decide)).write y (by decide)).write e (by decide)).write
    f (by decide)).write r (by decide)
  refine ⟨t,(assemble.seq (compute.seq (gather.seq right))).mono ?_,
    SparsePage.reordered π test,
    r.vector (f.vector (e.vector cap (by decide)) (by decide)) (by decide),
    r.vector (f.vector costs (by decide)) (by decide),r.regs.trans g,stable,?_⟩
  · simp only [Network.testTime,boundaryCost,seedOwners_length,endpoints,List.length_ofFn,
      Fintype.card_option,nz,balance_size]
    omega
  intro j l off z
  simp at off
  obtain ⟨b,c,d,l,q⟩ := off
  exact r.packed (f.packed (e.packed (keep z l q) c) d) b

end GraphAlgorithms.Congestion.Network.Balance

import Algorithms.Graph.FairFlow.AboveTables
import Algorithms.Graph.Congestion.EngineInitialize

/-! Place a shared forest after the pruning tables. Register 4 retains
the adjacency address while the initializer uses register 8 instead. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {G : Network V E}
    {b q w m a p H endAt outer F : ℕ} {s t : Data real 25}
    {order : Fin m ≃ E} {game : Block} {tape : Tape V b (confidence b b)}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "K" => confidence b b
local notation "top" => Incidences.limit a N m
local notation "tableEnd" => testLimit endAt b N

open Extractor
local notation "M" => Fintype.card E

def initialLayout (V E : Type) [Fintype V] [Fintype E] :=
  Extractor.layout (pathWidth V) (Fintype.equivFin V).toEmbedding (Fintype.equivFin E).toEmbedding

local notation "L" => initialLayout V E

def reserveRegs : Fin 24 ↪ Fin 25 :=
  (Equiv.swap 4 8).toEmbedding.trans (localReg 1)

def reserveForest (V E : Type) [Fintype V] [Fintype E] (q : ℕ) :=
  rename reserveRegs (initializeForest (initialLayout V E) (pathWidth V) q)

def Reserved (G : Network V E) (q w : ℕ) : Permanent := EmptyForest G (initialLayout V E) q w

omit [DecidableEq E] in
theorem reserveForest_spec (fit : q+(L).scratch < 2^w) :
    Install w q (q+(L).scratch) (4*(L).scratch+29) (reserveForest V E q) (Reserved G q w) := by
  refine ⟨Nat.le_add_right ..,?_,?_⟩
  · intro mem other h same
    have pos := intervals (vertices := (Fintype.equivFin V).toEmbedding)
      (edges := (Fintype.equivFin E).toEmbedding)
    exact EmptyForest.keep h (fun i lo _ => same i lo) (by unfold initialLayout; omega)
  intro s z o
  obtain ⟨t,e,out,_,keep⟩ := initializeForest_spec (s := view reserveRegs s)
    (vertices := (Fintype.equivFin V).toEmbedding) (edges := (Fintype.equivFin E).toEmbedding)
    G z o fit
  have go := Registers.within reserveRegs e
  refine ⟨_,go,out,?_,keep⟩
  intro i hi
  apply Frame.saved go
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

def installRate (b : ℕ) := 1024*(b+1)

omit [DecidableEq V] [DecidableEq E] in
theorem reserve_price (g : G.Input b) :
    4*(L).scratch+29 ≤ installRate b*(N+2*M+1) := by
  have le := g.pathWidth_le
  have small : pathWidth V ≤ N+1 := by unfold pathWidth; have := Nat.log2_le_self N; split <;> omega
  have sq := Nat.mul_le_mul le small
  have prod := Nat.mul_le_mul_right N le
  unfold initialLayout installRate
  rw [workspace,pow_two,mul_assoc 32]
  rw [Nat.mul_add,Nat.mul_one] at sq
  ring_nf at sq prod ⊢
  omega

end GraphAlgorithms.Congestion.Network.Traversal

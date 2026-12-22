import Algorithms.Graph.FairFlow.BeginGame
import Algorithms.Graph.Congestion.WeightColumn
import Algorithms.Matrix.Vector.Dot

/-! Read the active mass by a compact dot product. The root weights
always refer to the original region, including after a game removes
some of its vertices. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] {G : Network V E}
    {b q w n m a p H endAt : ℕ} {s t : D}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
local notation "K" => confidence b b
variable [DecidableEq V] [Fintype E] [DecidableEq E] {order : Fin m ≃ E}
    {tape : Tape V b (confidence b b)} {game : Block}
local notation "top" => Incidences.limit a N m
variable {ps : List (V → V)} {l : Layout (Fintype.card V)} {x : Region V b (confidence b b)}
local notation "T" => gameRounds b (confidence b b)
variable {xs : List (Region V b (confidence b b))} {ys : List (V × List V)} {i : ℕ}
local notation "live" => RoundFrame G order q a w endAt ps l x xs ys
variable {A : Finset V} {y : Position V} {r : ℕ}
variable {W : Finset V} {P : V → V}

theorem active_dot (f : V → ℝ) (sub : W ⊆ A) :
    dotProduct (COO.pack A (fun v => if v ∈ W then 1 else 0) ∘ physical A)
      (COO.pack A f ∘ physical A) = ∑ v ∈ W, f v := by
  let g (v : V) := if v ∈ W then f v else 0
  have eq : ∑ v ∈ A, g v = ∑ v ∈ W, f v := by
    rw [← show A.filter (· ∈ W) = W by ext v; simp; exact fun h => sub h, sum_filter]
  rw [← eq,← sum_attach A g]
  apply Fintype.sum_equiv (regionOrder A)
  intro i
  simp [COO.pack,physical,g,ite_mul]

def activeMass : Block :=
  .seq (.op (.alu .wordSub 4 ![18,3])) <| .seq (.op (.copy 5 15)) Kernel.dot

omit [DecidableEq E] in
theorem activeMass_spec (sub : W ⊆ A)
    (one : s.regs 1 = .inl 1) (len : s.regs 2 = .inl A.card)
    (nreg : s.regs 3 = .inl N) (ptr : s.regs 15 = .inl r) (tmp : s.regs 18 = .inl l.tmp)
    (low : l.tmp ≤ r) (fit : r+A.card < 2^w)
    (mask : OutputsSlice s.mem l.mask (flags A W))
    (weights : OutputsSlice s.mem r (charges G P A)) :
    ∃ t, ExecWithin w activeMass s t (A.card*9+6) ∧
      t.regs 11 = .inr (∑ v ∈ W, G.rootWeight P A v) ∧ t.mem = s.mem := by
  have topEq : l.tmp = l.mask+N := rfl
  have card := card_le_univ A
  have head := exec_wordSub (w := w) (dst := 4) tmp nreg (by omega) (by omega)
  rw [show l.tmp-N=l.mask by omega] at head
  have copy := exec_copy (s := s.set 4 (.inl l.mask)) (dst := 5) (a := 15) (n := r) ptr
    (by omega : r < 2^w)
  let d := (s.set 4 (.inl l.mask)).set 5 (.inl r)
  unfold flags at mask
  unfold charges at weights
  rw [← column_eq A (G.rootWeight P A)] at weights
  have sz : Fintype.card ↥A = A.card := Fintype.card_coe _
  obtain ⟨t,go,out,_,mem⟩ := Kernel.dot_spec (s := d) (p := l.mask) (q := r)
    ⟨one,by rw [sz]; exact len⟩ rfl rfl (by omega : Fintype.card ↥A < 2^w)
    (by omega) (by omega) ((column_iff _).mp mask) ((column_iff _).mp weights)
  rw [active_dot _ sub] at out
  rw [sz] at go
  exact ⟨t,(head.within.seq (copy.within.seq go)).mono (by omega),out,mem⟩

end GraphAlgorithms.Congestion.Network.Traversal

import Algorithms.Graph.FairFlow.TablePrice

/-! A one-time setup can install data that every regional call shares.
Neither the graph setup nor any later level can overwrite that area. -/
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

abbrev Permanent := (ℕ → ℕ ⊕ ℝ) → Prop

structure Install (w base limit cost : ℕ) (init : Code real 25) (P : Permanent) : Prop where
  order : base ≤ limit
  stable : ∀ mem other, P mem → (∀ j, base ≤ j → other j = mem j) → P other
  run : ∀ s : Data real 25, s.regs 0 = .inl 0 → s.regs 1 = .inl 1 →
    ∃ u, ExecWithin w init s u cost ∧ P u.mem ∧
      (∀ i ∈ ([0,1,2,4,7,24] : List (Fin 25)), u.regs i = s.regs i) ∧
      ∀ i, i < base ∨ limit ≤ i → u.mem i = s.mem i

theorem graphCost_add (n m b H F : ℕ) (pos : 1 ≤ b) :
    F*(n+2*m+1)+graphCost n m b H ≤ graphCost n m b (H+F) := by
  have lo := Nat.mul_le_mul_left F (Nat.le_mul_of_pos_left (n+2*m+1) pos)
  unfold graphCost totalCost levelCost
  ring_nf at lo ⊢
  omega

theorem MaskFor.install {init : Code real 25} {P : Permanent} {cost : ℕ}
    (run : MaskFor G b w H endAt game (fun ps l x d =>
      Call G order q a w endAt ps l x d ∧ shared G endAt w ps d ∧ P d.mem))
    (setup : Install w tableEnd outer cost init P)
    (price : cost ≤ F*(N+2*m+1)) (pos : 1 ≤ b)
    (limit : bound (top+N+N) N b+3 ≤ endAt) (room : outer < 2^w) :
    BuildRows G order b q a w (tablePrice b H+F) outer (.seq init (fromTables endAt game)) := by
  intro tape z p measured data input edges count sep wide
  obtain ⟨u,load,extra,reg,safe⟩ := setup.run z input.zero input.one
  have high : endAt ≤ tableEnd :=
    le_trans (by omega : endAt ≤ endAt+b*N+N*N) (le_max_left ..)
  have above : a ≤ tableEnd := by unfold bound Incidences.limit at limit; omega
  have size := data.space
  have stored : Draws q a tape (view (localReg 1) u) := by
    refine ⟨data.start,size,?_,Algebraic.Record.keepSlice data.info ?_⟩
    · intro i j r v
      have fit := (signAddr enumV i j r v).isLt
      exact (safe _ (by omega)).trans (data.words i j r v)
    intro i _ hi
    change i < a-3+3 at hi
    exact safe i (by omega)
  have start : Incidences.Input (view (localReg 1) u) N a p :=
    ⟨⟨(reg 1 (by decide)).trans input.one,(reg 2 (by decide)).trans input.len⟩,
      (reg 0 (by decide)).trans input.zero,(reg 4 (by decide)).trans input.dir,
      (reg 7 (by decide)).trans input.graph⟩
  obtain ⟨t,go,out,last,whereAt,keep⟩ := run.withTables setup.stable extra measured stored start
    (Algebraic.Record.keepSlice edges (by
      intro i _ hi
      rw [Graph.cells_length] at hi
      exact safe i (by omega))) ((reg 24 (by decide)).trans count) sep wide limit
      (setup.order.trans_lt room)
  refine ⟨t,(load.seq go).mono ?_,out,last,whereAt,
    fun i lo hi => (keep i lo (by have := setup.order; omega)).trans (safe i (by omega))⟩
  exact (Nat.add_le_add price (tableCost_le ..)).trans (graphCost_add _ _ _ _ _ pos)

end GraphAlgorithms.Congestion.Network.Traversal

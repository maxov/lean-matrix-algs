import Algorithms.Graph.Congestion.Theory.Pool

/-! State for sparse matching extraction. Only unlinked edges store
their current signed values directly. Linked edges are represented
by the weighted path index. Supply and sink tables are updated at a
single vertex. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset Classical DynamicForest
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {f : E → ℝ} {F : Finset E} {s t : V} {D : V → V → Prop}
  {w : ℕ}

def seekRoot (a : Index V) (w n : ℕ) (s : V) : Index V × V × ℕ :=
  let e := a.view w n s
  (a.prefer e,e.path.last?.getD s,e.splices)

theorem Indexed.seekRoot {a : Index V} (ok : G.Indexed f F a D)
    (h : G.Forest f F) (size : Fintype.card V < 2^w) (s : V) :
    let z := Network.seekRoot a w (Fintype.card V) s
    z.2.1 = (G.query f F s).1 ∧
    ∃ L, G.Indexed f F z.1 L ∧
    z.2.2 + DynamicForest.potential (G.successor f F) L ≤
      DynamicForest.potential (G.successor f F) D + (1+2*w) := by
  obtain ⟨cost,v,weights⟩ := ok.holds
  obtain ⟨next,_,work⟩ := v.view h.rooted size s
  refine ⟨?_,_,⟨⟨_,next,weights⟩⟩,work⟩
  simp [Network.seekRoot,Index.view,h.indexed_root v size]

structure Sources (b : V → ℝ) (xs : List V) : Prop where
  unique : xs.Nodup
  mem : ∀ v, v ∈ xs ↔ b v ≠ 0

def popSupply (b : V → ℝ) (s : V) (xs : List V) (q : ℝ) :=
  if b s = q then xs else s::xs

omit [Fintype V] in
theorem Sources.pop {b : V → ℝ} {xs : List V} (p : Sources b (s::xs)) (q : ℝ) :
    Sources (debit b s q) (popSupply b s xs q) := by
  obtain ⟨off,nd⟩ := List.nodup_cons.mp p.unique
  constructor
  · unfold popSupply; split
    · exact nd
    exact p.unique
  intro x
  by_cases eq : x = s
  · subst x
    unfold popSupply; split <;> simp_all [debit,sub_eq_zero]
  have m := p.mem x
  unfold popSupply
  split <;> simpa [debit,eq,Ne.symm eq] using m

structure Engine (V E : Type) where
  supply : V → ℝ
  sink : V → ℝ
  active : List V
  index : Index V
  pool : Pool V E

def startEngine (G : Network V E) (b r : V → ℝ) (f : E → ℝ) : Engine V E :=
  ⟨b,r,balanceStack b,Index.init (fun _ => 0),G.pool f⟩

structure Running (G : Network V E) (a : Engine V E) (f : E → ℝ) (F : Finset E)
    (D : V → V → Prop) : Prop where
  forest : G.Forest f F
  index : G.Indexed f F a.index D
  queues : G.Queued f F a.pool
  list : Sources a.supply a.active
  le : ∀ v, a.supply v - a.sink v ≤ G.net f v
  hb : ∀ v, 0 ≤ a.supply v
  hr : ∀ v, 0 ≤ a.sink v

theorem startEngine_spec {b r : V → ℝ} (le : ∀ v, b v-r v ≤ G.net f v)
    (hb : ∀ v, 0 ≤ b v) (hr : ∀ v, 0 ≤ r v) :
    G.Running (G.startEngine b r f) f ∅ (fun _ _ => False) := by
  refine ⟨G.empty_forest _,⟨⟨fun _ => 0,?_,by simp [Tracks]⟩⟩,pool_spec ..,
    ⟨balanceStack_unique _,by simp [startEngine]⟩,le,hb,hr⟩
  rw [show G.successor f ∅ = fun _ _ => False by ext; simp [successor]]
  exact Index.initial _

abbrev Shipment (V : Type) := V × V × ℝ

def record : Option (Shipment V) → (V → V → ℝ) → (V → V → ℝ)
  | none,M => M
  | some (s,t,q),M => augment M s t q

structure EngineStep (V E : Type) where
  next : Engine V E
  transfer : Option (Shipment V)
  cuts : ℕ
  splices : ℕ

def fuel (a : Engine V E) (f : E → ℝ) (F : Finset E) :=
  credit a.supply a.sink f F

def debt (G : Network V E) (f : E → ℝ) (F : Finset E) (D : V → V → Prop) :=
  DynamicForest.potential (G.successor f F) D

structure Advances (G : Network V E) (a : Engine V E) (f : E → ℝ) (F : Finset E)
    (D : V → V → Prop) (w : ℕ) (z : EngineStep V E) : Prop where
  positive : ∀ x ∈ z.transfer.toList, 0 < x.2.2
  step : ∃ j T L, G.Running z.next j T L ∧ fuel z.next j T < fuel a f F ∧
    z.splices + G.debt j T L ≤ G.debt f F D + (1+z.cuts)*(4*(1+3*w)) ∧
    pending z.next.supply z.next.sink j + z.transfer.toList.length ≤ pending a.supply a.sink f ∧
    ∀ M n, G.Extraction z.next.supply z.next.sink j T M n →
      G.Extraction a.supply a.sink f F (record z.transfer M) (n+1+z.cuts)

end GraphAlgorithms.Congestion.Network

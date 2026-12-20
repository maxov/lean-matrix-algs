import GraphAlgorithms.Banked.Graph

/-! A difference array for all prefix cut boundaries. Each edge contributes
twice, including loops (whose two contributions cancel). -/
namespace RealRAM.Sweep
noncomputable section
open Finset
variable {n m : ℕ}

abbrev Order (n : ℕ) := Equiv.Perm (Fin n)

/-- Vertices in ascending order in natural bank 3, ranks in natural bank 4.
Bank 1 of the real memory holds the scores. -/
structure Table (G : Graph n m) (x : Vec n) (π : Order n) (s : Memory) : Prop where
  graph : G.Stored s
  scores : Holds 1 x s
  vertex : ∀ i : Fin n, s.nat 3 i = (π i).val
  rank : ∀ i : Fin n, s.nat 4 i = (π.symm i).val

variable {G : Graph n m} {π : Order n} {x : Vec n} {s t : Memory}

theorem Table.keep {a : BankId} (h : Table G x π s) (f : ScalarFrame a s t)
    (h0 : 0 ≠ a) (h1 : 1 ≠ a) : Table G x π t :=
  ⟨h.graph.keep f h0, f.keep h1 h.scores,
   fun i => by rw [f.nat, h.vertex i], fun i => by rw [f.nat, h.rank i]⟩

def lo (G : Graph n m) (π : Order n) (e : Fin m) :=
  min (π.symm (G.src e)) (π.symm (G.dst e))

def hi (G : Graph n m) (π : Order n) (e : Fin m) :=
  max (π.symm (G.src e)) (π.symm (G.dst e))

def diff (G : Graph n m) (π : Order n) : Vec n :=
  Graph.gather (lo G π) G.weight + Graph.gather (hi G π) (-G.weight)

def lowerAddr : NatExpr 1 true :=
  let a := NatExpr.load 4 Graph.leftAddr
  let b := NatExpr.load 4 Graph.rightAddr
  .sub a (.sub a b)

def upperAddr : NatExpr 1 true :=
  let a := NatExpr.load 4 Graph.leftAddr
  let b := NatExpr.load 4 Graph.rightAddr
  .add (.sub a b) b

theorem lower_eval (h : Table G x π s) (e : Fin m) :
    lowerAddr.read (RealRAM.push e.val emptyEnv) s = (lo G π e).val := by
  let a := s.nat 4 (s.nat 1 e)
  let b := s.nat 4 (s.nat 2 e)
  change a - (a - b) = _
  have key : a - (a - b) = min a b := by omega
  rw [key]
  unfold a b
  rw [h.graph.src, h.graph.dst, h.rank, h.rank]
  rfl

theorem upper_eval (h : Table G x π s) (e : Fin m) :
    upperAddr.read (RealRAM.push e.val emptyEnv) s = (hi G π e).val := by
  let a := s.nat 4 (s.nat 1 e)
  let b := s.nat 4 (s.nat 2 e)
  change a - b + b = _
  have key : a - b + b = max a b := by omega
  rw [key]
  unfold a b
  rw [h.graph.src, h.graph.dst, h.rank, h.rank]
  rfl

def difference : Extended 0 :=
  zeros (header 0) 2 ;;
  scatter (header 1) 2 lowerAddr (.load 0 idx) ;;
  scatter (header 1) 2 upperAddr (Graph.negative (.load 0 idx))

theorem difference_spec (G : Graph n m) (x : Vec n) (π : Order n) :
    Hoare difference (Table G x π)
      (fun t => Table G x π t ∧ Holds 2 (diff G π) t)
      ((3 + n*5) + ((3 + m*29) + (3 + m*31))) := by
  apply liftHoare
  intro s h
  apply (zeros_spec s (header 0) 2 h.graph.vertices).bind
  rintro a ⟨f, hf⟩
  have ha := h.keep f (by decide) (by decide)
  apply (scatter_spec emptyEnv a (header 1) 2 lowerAddr (.load 0 idx) (lo G π) G.weight 0
    ha.graph.edges hf (fun e u g =>
      let hu := ha.keep g (by decide) (by decide)
      ⟨lower_eval hu e, hu.graph.weight e⟩)).bind
  rintro b ⟨g, hg⟩
  have hb := ha.keep g (by decide) (by decide)
  have start : Holds 2 (Graph.gather (lo G π) G.weight) b := fun i => by
    simpa [Graph.gather] using hg i
  apply (scatter_spec emptyEnv b (header 1) 2 upperAddr (Graph.negative (.load 0 idx))
    (hi G π) (-G.weight) _ hb.graph.edges start ?_).post
  · exact fun _ ht => ⟨hb.keep ht.1 (by decide) (by decide), ht.2⟩
  intro e u hu
  have t := hb.keep hu (by decide) (by decide)
  refine ⟨upper_eval t e, ?_⟩
  change 0 - u.scalar 0 e = -G.weight e
  rw [t.graph.weight e, zero_sub]

end
end RealRAM.Sweep

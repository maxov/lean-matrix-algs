import Algorithms.Graph.Basic.Theory.Approximation
import Algorithms.Laplacian.Elimination.Theory.Multiedges

/-! Collapse parallel and reversed edges and remove loops and zero weights.
Use a single key for the unordered pair. The result preserves every
energy exactly. -/
namespace GraphAlgorithms.Coalesce
open MatrixAlgorithms GraphAlgorithms.Elim
noncomputable section
variable {n m : ℕ}

def key (G : Graph n m) (e : Fin m) : Fin (n*n) :=
  finProdFinEquiv (min (G.src e) (G.dst e),max (G.src e) (G.dst e))

def totals (G : Graph n m) := Graph.gather (key G) G.weight

def emit (v : Vec (n*n)) (i : Fin (n*n)) : Bag n :=
  if h : i.divNat < i.modNat ∧ 0 < v i then [⟨i.divNat,i.modNat,v i,h.2⟩] else []

def edges (v : Vec (n*n)) := (List.finRange (n*n)).flatMap (emit v)

def result (G : Graph n m) := graph (edges (totals G))

theorem nonneg (G : Graph n m) (i : Fin (n*n)) : 0 ≤ totals G i := by
  unfold totals Graph.gather
  exact Finset.sum_nonneg fun e _ => by split <;> [exact G.nonneg _; exact le_rfl]

def delta (x : Vec n) (i : Fin (n*n)) :=
  if i.divNat < i.modNat then (x i.divNat - x i.modNat)^2 else 0

theorem delta_key (G : Graph n m) (x : Vec n) (e : Fin m) :
    delta x (key G e) = (x (G.src e)-x (G.dst e))^2 := by
  have eq : ((key G e).divNat,(key G e).modNat) =
      (min (G.src e) (G.dst e),max (G.src e) (G.dst e)) := finProdFinEquiv.symm_apply_apply _
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  unfold delta
  rw [a,b]
  rcases lt_trichotomy (G.src e) (G.dst e) with h|h|h
  · rw [min_eq_left h.le,max_eq_right h.le,ite_eq_left h]
  · simp [h]
  rw [min_eq_right h.le,max_eq_left h.le,ite_eq_left h]
  ring

theorem energy (G : Graph n m) (x : Vec n) : (result G).energy x = G.energy x := by
  have one (i : Fin (n*n)) :
      ((emit (totals G) i).map (cost x)).sum = totals G i * delta x i := by
    unfold emit delta
    have nn := nonneg G i
    split_ifs with h h₁ h₂
    · simp [cost]
    · exact (h₁ h.1).elim
    · have z : totals G i = 0 := by grind
      simp [z]
    simp
  have sum (l : List (Fin (n*n))) :
      ((l.flatMap (emit (totals G))).map (cost x)).sum =
        (l.map (fun i => totals G i * delta x i)).sum := by
    induction l with
    | nil => rfl
    | cons _ _ ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,one,ih,
        List.map_cons,List.sum_cons]
  rw [result,Elim.energy,edges,sum,← Fin.sum_univ_def,G.energy_eq]
  simp only [totals,Graph.gather,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => by simp [delta_key]

end
end GraphAlgorithms.Coalesce

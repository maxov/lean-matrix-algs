import Algorithms.Laplacian.Sampling.Quantile.Theory.Basic

/-! One weighted incidence star and its sampled replacement. -/
namespace GraphAlgorithms.Elim
open MatrixAlgorithms (Vec)
noncomputable section
variable {n : ℕ}

structure Star (n : ℕ) where
  input : Quantile.Input
  ends : Fin input.n → Fin n

def Star.choose (a : Star n) (p : Pair a.input.n) : Edge n :=
  ⟨a.ends p.1,a.ends p.2,a.input.w p.1 * a.input.w p.2 / (a.input.w p.1 + a.input.w p.2),
   div_pos (mul_pos (a.input.pos _) (a.input.pos _)) (add_pos (a.input.pos _) (a.input.pos _))⟩

def Star.edge (a : Star n) (j : Fin a.input.n) := a.choose (a.input.pairs j)

def Star.result (a : Star n) : Graph n a.input.n :=
  ⟨fun i => (a.edge i).a,fun i => (a.edge i).b,fun i => (a.edge i).w,
    fun i => (a.edge i).pos.le⟩

def request (L : Bag n) (k : Fin n) (u v : Vec (degree L k))
    (hu : ∀ i, u i ∈ Set.Ico 0 1) (hv : ∀ i, v i ∈ Set.Ico 0 1) : Star n :=
  ⟨⟨_,weights L k,u,v,weights_pos L k,hu,hv⟩,endpoint L k⟩

end
end GraphAlgorithms.Elim

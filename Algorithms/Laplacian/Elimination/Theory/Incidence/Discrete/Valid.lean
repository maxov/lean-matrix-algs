import Algorithms.Laplacian.Elimination.Theory.Incidence.Discrete.Path

namespace GraphAlgorithms.Elim.Incidence.Discrete
open Finset
variable {n q R : ℕ} {a : Store (n+1)} {v : Fin q → Fin (n+1)}

theorem valid (ω : ℕ → Fin R) (inj : Function.Injective v) (a : Store (n+1)) :
    Path (univ.image v) a (path ω v a).1 := by
  induction q generalizing a with
  | zero =>
    rw [show univ.image v = ∅ by ext; simp, path]
    exact .stop a
  | succ q ih =>
    let i := pivot q (ω q)
    let k := v i
    let t := row ω a k
    rw [path]
    refine .step (k := k) (mem_image.mpr ⟨i,mem_univ _,rfl⟩) t ?_
    rw [show (univ.image v).erase k = _ from erase_pool inj i]
    exact ih (inj.comp (Pool.remove_inj i)) _

end GraphAlgorithms.Elim.Incidence.Discrete

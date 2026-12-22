import Algorithms.Graph.Examples.Theory.Path

/-! Maximum loads at vertex 1 (the second vertex) of the four-vertex unit path. -/
namespace GraphAlgorithms.Electrical
open MatrixAlgorithms (Vec)
open Matrix
noncomputable section

/-- A unit dipole solve recovers the difference of two resolvent rows. -/
private theorem row_diff (i j : Fin 4) (d : Vec 4)
    (h : (1 + path.lap) *ᵥ d = Cut.indicator {i} - Cut.indicator {j}) :
    P path i - P path j = d := by
  rw [unique path h, mulVec_sub]
  ext k
  simp only [Pi.sub_apply, hit, Finset.sum_singleton]
  have hs (x : Fin 4) : P path k x = P path x k := congrFun (congrFun (symmetric path) x) k
  rw [hs i, hs j]

private theorem max_load (e : Fin 3) (d : Vec 4)
    (h : (1 + path.lap) *ᵥ d = Cut.indicator {path.src e} - Cut.indicator {path.dst e}) :
    IsGreatest (Set.range (fun S => |current path S e|)) ((∑ k, |d k|) / 2) := by
  have ht := load_formula path e 1 one_pos
  have hw : path.weight e = 1 := rfl
  simp only [hw, div_one, one_mul, tv, ← Pi.sub_apply, row_diff _ _ _ h] at ht
  exact ht

private theorem shift (d : Vec 4) :
    (1 + path.lap) *ᵥ d =
      ![d 0 + (d 0 - d 1), d 1 + ((d 1 - d 2) - (d 0 - d 1)),
        d 2 + ((d 2 - d 3) - (d 1 - d 2)), d 3 - (d 2 - d 3)] := by
  rw [add_mulVec, one_mulVec, path.lap_apply, path.transpose_apply]
  ext k
  fin_cases k <;> simp (config := { decide := true }) [Graph.gather, Graph.flux, path,
    Fin.sum_univ_succ] <;> ring

theorem path_load_zero : IsGreatest (Set.range (fun S => |current path S 0|)) (8/21) := by
  have h := max_load 0 ![8/21,-5/21,-2/21,-1/21] (by
    rw [shift]
    ext k
    fin_cases k <;> simp (config := { decide := true }) [Cut.indicator, path] <;> norm_num)
  norm_num [Fin.sum_univ_succ] at h ⊢
  exact h

theorem path_load_one : IsGreatest (Set.range (fun S => |current path S 1|)) (9/21) := by
  have h := max_load 1 ![3/21,6/21,-6/21,-3/21] (by
    rw [shift]
    ext k
    fin_cases k <;> simp (config := { decide := true }) [Cut.indicator, path] <;> norm_num)
  norm_num [Fin.sum_univ_succ] at h ⊢
  exact h

theorem path_load_mean :
    ((sSup (Set.range (fun S => |current path S 0|)))^2 +
     (sSup (Set.range (fun S => |current path S 1|)))^2) / 2 = 145/882 := by
  rw [path_load_zero.csSup_eq, path_load_one.csSup_eq]
  norm_num

end
end GraphAlgorithms.Electrical

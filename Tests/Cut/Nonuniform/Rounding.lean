import Applications.Cut.Nonuniform.Reduction.Theory.EndToEnd

-- One deterministic draw on a three-vertex path.
namespace SC.Examples
def cap (x y : Fin 3) : ℚ :=
  if x = 0 ∧ y = 1 then 1 else if x = 1 ∧ y = 2 then 4 else 0
def dem (x y : Fin 3) : ℚ := if x = 0 ∧ y = 2 then 1 else 0

-- Gram matrix of the three path vectors.
def Q (x y : Fin 3) : ℚ := (min x.val y.val : ℕ)

#guard SC.fromBits Q cap dem (m := 1) (fun _ _ => true) == ({1,2} : Finset (Fin 3))
end SC.Examples

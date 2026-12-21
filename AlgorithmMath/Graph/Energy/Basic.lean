import AlgorithmMath.Graph.Cut.Basic

/-! Edge-list energy and cut capacity as energy on an indicator vector.
The partial sum gives the meaning of a prefix of the edge list. -/
namespace GraphAlgorithms
open MatrixAlgorithms (Vec)
noncomputable section

structure EnergyInput where
  n : ℕ
  m : ℕ
  graph : Graph n m
  x : Vec n

namespace EnergyInput
abbrev Edge := ℕ × ℕ × ℝ
def edges (a : EnergyInput) : List Edge :=
  List.ofFn fun i => ((a.graph.src i).val,(a.graph.dst i).val,a.graph.weight i)

def pack (a : EnergyInput) := (a.edges,List.ofFn a.x)

theorem injective : Function.Injective pack := by
  rintro ⟨n,m,⟨u,v,w,h⟩,x⟩ ⟨p,q,⟨u',v',w',h'⟩,x'⟩ e
  obtain ⟨l,r⟩ := Prod.mk.inj e
  have en : n = p := by simpa using congrArg List.length r
  have em : m = q := by simpa [edges] using congrArg List.length l
  subst p; subst q
  have he := List.ofFn_injective l
  have eu : u = u' := funext fun i => Fin.ext (congrArg Prod.fst (congrFun he i))
  have ev : v = v' := funext fun i => Fin.ext (congrArg (fun e : Edge => e.2.1) (congrFun he i))
  have ew : w = w' := funext fun i => congrArg (fun e : Edge => e.2.2) (congrFun he i)
  have ex : x = x' := List.ofFn_injective r
  subst u'; subst v'; subst w'; subst x'; rfl

def term (a : EnergyInput) (i : ℕ) : ℝ :=
  if h : i < a.m then
    let e : Fin a.m := ⟨i,h⟩
    a.graph.weight e * (a.x (a.graph.src e) - a.x (a.graph.dst e))^2
  else 0

def partialEnergy (a : EnergyInput) (i : ℕ) := ∑ j ∈ Finset.range i, a.term j

theorem complete (a : EnergyInput) : a.partialEnergy a.m = a.graph.energy a.x := by
  rw [Graph.energy_eq,partialEnergy,← Fin.sum_univ_eq_sum_range]
  simp [term]

end EnergyInput

def energy (a : EnergyInput) := a.graph.energy a.x

namespace Cut
def membership {n m : ℕ} (G : Graph n m) (S : Finset (Fin n)) : EnergyInput :=
  ⟨n,m,G,indicator S⟩

def input (a : Instance) : EnergyInput := membership a.graph a.side

theorem injective : Function.Injective input := by
  rintro ⟨n,m,G,S,h⟩ ⟨n',m',G',S',h'⟩ e
  simp only [input,membership,EnergyInput.mk.injEq] at e
  obtain ⟨rfl,rfl,g,v⟩ := e
  cases eq_of_heq g
  have he := eq_of_heq v
  have hs : S = S' := by
    ext i
    have h := congrFun he i
    by_cases hi : i ∈ S <;> by_cases hi' : i ∈ S' <;> simp_all [indicator]
  subst S'; rfl

end Cut
end
end GraphAlgorithms

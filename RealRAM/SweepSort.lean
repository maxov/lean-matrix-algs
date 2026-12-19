import RealRAM.Sort
import RealRAM.Sweep
import RealRAM.Examples

/-! End-to-end sweep rounding. The sorted order, inverse ranks and
median are not part of the input. The output is a membership vector. -/
namespace RealRAM.Sweep
noncomputable section
open Finset
variable {n m : ℕ}

def program := Tournament.sort ;; scan
def time (n m : ℕ) := Tournament.sortTime n + scanTime n m

theorem program_spec (G : Graph n m) (x : Vec n) (nonconst : ∃ i j, x i < x j) :
    Triple program (fun s => G.Stored s ∧ Holds 1 x s) (Result G x) (time n m) := by
  apply liftTriple
  rintro s ⟨h,hx⟩
  apply (Tournament.sort_spec s x h.vertices hx).bind
  rintro t ⟨p,π,mono,rank,inv⟩
  have gt : G.Stored t :=
    ⟨p.size h.vertices, by rw [p.nat 0 (by decide),h.edges],
     fun i => by rw [p.nat 1 (by decide),h.src i],
     fun i => by rw [p.nat 2 (by decide),h.dst i],
     fun i => by rw [p.real,h.weight i]⟩
  have xt : Holds 1 x t := fun i => by rw [p.real,hx i]
  apply (scan_signed_spec G x π mono nonconst).weaken _ (fun _ => id) le_rfl
  rintro u hu
  subst u
  exact ⟨gt,xt,rank,inv⟩

structure Request where
  n : ℕ
  m : ℕ
  graph : Graph n m
  x : Vec n
  nonconst : ∃ i j, x i < x j

def input : Rep Request := fun a s => a.graph.Stored s ∧ Holds 1 a.x s

def correct (a : Request) (out : Packed) :=
  ∃ S, Best a.graph a.x S ∧ (∃ μ, Median a.x μ ∧ BestAt a.graph a.x μ S) ∧
    out = ⟨a.n, Cut.indicator S⟩

theorem solvable : SolvableInTime input (vectorRep 4) (fun _ => True) correct
    (fun a => time a.n a.m) := by
  refine ⟨?_, vector_unique 4, program, ?_⟩
  · intro a _
    obtain ⟨s,h,hx,_⟩ := SystemInput.total ⟨a.n,a.m,a.graph,a.x,0⟩
    exact ⟨s,h,hx⟩
  intro a _
  apply (program_spec a.graph a.x a.nonconst).post
  rintro t ⟨g,S,b,med,hout⟩
  exact ⟨_,⟨S,b,med,rfl⟩,g.vertices,hout⟩

theorem time_bound (n m : ℕ) :
    time n m ≤ 46 + 305*n + 93*(n*Nat.log 2 n) + 60*m := by
  have := Tournament.sort_bound n
  unfold time scanTime
  omega

theorem growth (L : Filter Request) :
    Asymptotics.IsBigO L (fun a => (time a.n a.m : ℝ))
      (fun a => ((a.m + a.n * Nat.log 2 a.n : ℕ) : ℝ)) := by
  apply bigO_of_le L 421
  intro a
  obtain ⟨i,j,h⟩ := a.nonconst
  have ne : i ≠ j := fun eq => (ne_of_lt h) (congrArg a.x eq)
  have size : 2 ≤ a.n := by omega
  have pos := Nat.log_pos (by decide : 1 < 2) size
  have le : a.n ≤ a.n * Nat.log 2 a.n := by simpa using Nat.mul_le_mul_left a.n pos
  exact (time_bound _ _).trans (by omega)

end
end RealRAM.Sweep

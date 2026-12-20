import RealRAM.Sort
import GraphAlgorithms.Banked.Sweep
import RealRAM.Layouts

/-! End-to-end sweep rounding. The sorted order, inverse ranks and
median are not part of the input. The output is a membership vector. -/
namespace RealRAM.Sweep
noncomputable section
open Finset
variable {n m : ℕ}

def program := Tournament.sort ;; scan
def time (n m : ℕ) := Tournament.sortTime n + scanTime n m

theorem program_spec (G : Graph n m) (x : Vec n) (nonconst : ∃ i j, x i < x j) :
    Hoare program (fun s => G.Stored s ∧ Holds 1 x s) (Result G x) (time n m) := by
  apply liftHoare
  rintro s ⟨h,hx⟩
  apply (Tournament.sort_spec s x h.vertices hx).bind
  rintro t ⟨p,π,mono,rank,inv⟩
  have gt : G.Stored t :=
    ⟨p.size h.vertices, by rw [p.nat 0 (by decide),h.edges],
     fun i => by rw [p.nat 1 (by decide),h.src i],
     fun i => by rw [p.nat 2 (by decide),h.dst i],
     fun i => by rw [p.scalar,h.weight i]⟩
  have xt : Holds 1 x t := fun i => by rw [p.scalar,hx i]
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

def inputLayout : Layout Request where
  holds := input
  total a := by
    let heads := fun i : ℕ => if i = 0 then a.n else a.m
    let src := pad (fun i => (a.graph.src i).val)
    let dst := pad (fun i => (a.graph.dst i).val)
    let s : Memory := ⟨fun b => if b = 0 then heads else if b = 1 then src else dst,
      fun b => if b = 0 then pad a.graph.weight else pad a.x⟩
    refine ⟨s, ⟨rfl, rfl, fun i => ?_, fun i => ?_, fun i => ?_⟩, fun i => ?_⟩ <;>
      simp [s, src, dst]
  unique := by
    rintro ⟨n,m,G,x,_⟩ ⟨u,v,H,y,_⟩ s ⟨g,hx⟩ ⟨h,hy⟩
    have en : n = u := g.vertices.symm.trans h.vertices
    have em : m = v := g.edges.symm.trans h.edges
    subst u v
    have eg : G = H := g.unique h
    have ex := Holds.unique x y s hx hy
    subst H y
    rfl

def algorithm : Algorithm inputLayout (vectorLayout 4) correct (fun a => time a.n a.m)
    program.writes true where
  program := program
  correct := by
    intro a s hs
    obtain ⟨⟨g,S,b,med,hout⟩,tm⟩ := program_spec a.graph a.x a.nonconst s hs
    exact ⟨⟨program.frame _ _, _, ⟨S,b,med,rfl⟩,g.vertices,hout⟩,tm⟩

theorem solvable : ComputableWithin inputLayout (vectorLayout 4) correct
    (fun a => time a.n a.m) true := algorithm.computable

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

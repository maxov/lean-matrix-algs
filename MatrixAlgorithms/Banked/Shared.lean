import RealRAM.Realization
import MatrixAlgorithms.Banked.OperatorService
import MatrixAlgorithms.Banked.VectorAdd

namespace RealRAM.Shared
open Bilinear
noncomputable section

/-- The product is live through the reduction. Only the final add can
overwrite it. Banks 0,1,2 hold the matrix and the two source vectors. -/
inductive Op where
  | applyA | norm | add
  deriving DecidableEq

def legal (u : ℕ) (schedule : List Op) : Bool :=
  decide (u ≠ 0 ∧ u ≠ 1 ∧ u ≠ 2 ∧ u ≠ 4) && schedule == [.applyA,.norm,.add]

structure Placement where
  u : ℕ
  valid : legal u [.applyA,.norm,.add]

def fresh : Placement := ⟨5,by decide⟩
def reuse : Placement := ⟨3,by decide⟩

variable {F : Family} (A : Operator F 0) (p : Placement)

theorem safe (p : Placement) : p.u ≠ 0 ∧ p.u ≠ 1 ∧ p.u ≠ 2 ∧ p.u ≠ 4 := by
  simpa [legal] using p.valid

def output : Layout (ℝ × Packed) where
  holds z s := s.scalar 4 0 = z.1 ∧ vectorRep 3 z.2 s
  total := by
    rintro ⟨v,x⟩
    exact ⟨⟨fun _ _ => x.n,fun b => if b = 4 then fun _ => v else pad x.x⟩,rfl,rfl,pad_val _⟩
  unique := by
    rintro ⟨v,x⟩ ⟨w,y⟩ s ⟨h,hx⟩ ⟨k,hy⟩
    exact Prod.ext (h.symm.trans k) (vector_unique 3 x y s hx hy)

def args (a : Input F) : PairInput := ⟨a.rows,A.action a.data a.x,a.y⟩

def retain : Algorithm (inputs A.storage) (pairLayout p.u 2 (safe p).2.2.1)
    (GraphOf (args A)) (fun a => A.cost a.data a.x) (scalarBank p.u) where
  program := A.code 1 p.u
  correct := by
    rintro a s ⟨hr,hc,m,x,y⟩
    obtain ⟨⟨f,z⟩,tm⟩ := A.call a.data a.x s (safe p).1.symm (safe p).2.1.symm hr hc m x s rfl
    exact ⟨⟨f.frame,_,rfl,(congrFun (congrFun f.nat 0) 0).trans hr,z,
      f.keep (safe p).2.2.1.symm y⟩,tm⟩

def finish (a : PairInput) := (dotProduct a.x a.x,VectorAdd.sum a)

def reduceAdd : Algorithm (pairLayout p.u 2 (safe p).2.2.1) output (GraphOf finish)
    (fun a => Dot.budget a.n + VectorAdd.budget a)
    (Region.union (scalarBank 4) (scalarBank 3)) where
  program := inner p.u p.u 4 false ;; VectorAdd.placed p.u 2 3
  correct := by
    rintro a s ⟨hn,x,y⟩
    have ne := (safe p).2.2.2
    obtain ⟨⟨f,v⟩,tm⟩ := inner_spec s p.u p.u 4 a.x a.x ne ne hn x x false s rfl
    obtain ⟨⟨g,_,rfl,z⟩,tn⟩ := (VectorAdd.atBanks p.u 2 3 (safe p).2.2.1).correct a _
      ⟨(congrFun (congrFun f.nat 0) 0).trans hn,f.keep ne x,f.keep (by decide) y⟩
    exact ⟨⟨f.frame.union g,_,rfl,
      (congrFun (g.scalar 4 (by simp [scalarBank])) 0).trans v,z⟩,Nat.add_le_add tm tn⟩

def result (a : Input F) : ℝ × Packed :=
  let u := A.action a.data a.x
  (dotProduct u u,⟨a.rows,u + a.y⟩)

def plan : Realization (inputs A.storage) output (GraphOf (result A)) false :=
  (reduceAdd p).realize.comp (retain A p).realize

theorem emitted : (plan A p).impl.program =
    A.code 1 p.u ;; inner p.u p.u 4 false ;; VectorAdd.placed p.u 2 3 := rfl

def time (a : Input F) := A.cost a.data a.x + (Dot.budget a.rows + (3 + 9 * a.rows))

theorem verified : ComputableWithin (inputs A.storage) output (GraphOf (result A)) (time A) :=
  (plan A reuse).impl.computable

theorem sameBudget : (plan A fresh).time = (plan A reuse).time := rfl

theorem both (a : Input F) (s : Memory) (h : (inputs A.storage).holds a s) :
    output.holds (result A a) (run (plan A p).impl.program emptyEnv s).value ∧
    (run (plan A p).impl.program emptyEnv s).usage.steps ≤ time A a := by
  obtain ⟨⟨_,_,rfl,out⟩,tm⟩ := (plan A p).impl.correct a s h
  exact ⟨out,tm⟩

end
end RealRAM.Shared

import GraphAlgorithms.Banked.IncidenceMeasured
import RealRAM.Realization

/-! Package the builder as a Realization. Its output layout permits zero
pivots, since positivity is only known after the spectral bound. -/
namespace GraphAlgorithms.Elim.Incidence
open RealRAM
noncomputable section
open MatrixAlgorithms.SparseFactor
variable {n m r : ℕ}

structure Problem (n m r : ℕ) where
  G : Graph n m
  d : Vec n
  pos : ∀ i, 0 < d i
  rhs : Vec n
  p : ℕ
  w : Supply (n+1) ((m+n)*r)

theorem loaded_unique {N M : ℕ} {w u : Supply N M} {s : Memory}
    (x : Loaded w s) (y : Loaded u s) : w = u := by
  have p : w.pick = u.pick := funext fun i => Subtype.ext ((x.pick i).symm.trans (y.pick i))
  have a : w.u = u.u := funext fun i => funext fun j =>
    Subtype.ext ((x.u i j).symm.trans (y.u i j))
  have b : w.v = u.v := funext fun i => funext fun j =>
    Subtype.ext ((x.v i j).symm.trans (y.v i j))
  cases w; cases u; congr

def problems (n m r : ℕ) : Layout (Problem n m r) where
  holds x := Source x.G x.d x.rhs x.p r x.w
  total x := ⟨_,encode_spec x.G x.d x.rhs x.p r x.w⟩
  unique := by
    rintro ⟨G,d,hd,b,p,w⟩ ⟨H,e,he,c,q,u⟩ s ⟨h,hp,_,x⟩ ⟨g,hq,_,y⟩
    have graph : G = H := h.graph.unique g.graph
    have diag : d = e := Holds.unique _ _ s h.diag g.diag
    have rhs : b = c := Holds.unique _ _ s h.rhs g.rhs
    have prec : p = q := hp.symm.trans hq
    have tape : w = u := loaded_unique x y
    subst_vars
    rfl

structure Raw (n : ℕ) where
  ops : List (Edit n)
  piv : Vec n

def factors (n : ℕ) : Layout (Raw n) where
  holds y s := Table y.ops s ∧ Holds 1 y.piv s
  total := by
    rintro ⟨l,x⟩
    let dst := fun i : Fin l.length => (l.get i).dst.val
    let src := fun i : Fin l.length => (l.get i).src.val
    let wt := fun i : Fin l.length => (l.get i).weight
    refine ⟨⟨fun b => if b = 0 then fun _ => l.length else if b = 3 then pad dst else pad src,
      fun b => if b = 1 then pad x else pad wt⟩,⟨rfl,?_,?_,?_⟩,pad_val x⟩
    · exact fun i hi => pad_val dst ⟨i,hi⟩
    · exact fun i hi => pad_val src ⟨i,hi⟩
    exact fun i hi => pad_val wt ⟨i,hi⟩
  unique := by
    rintro ⟨l,x⟩ ⟨k,y⟩ s ⟨h,hx⟩ ⟨g,hy⟩
    have eq : l = k := by
      apply List.ext_getElem (h.count.symm.trans g.count)
      intro i hi hj
      have a := Fin.ext ((h.dst i hi).symm.trans (g.dst i hj))
      have b := Fin.ext ((h.src i hi).symm.trans (g.src i hj))
      have c := (h.weight i hi).symm.trans (g.weight i hj)
      change l[i].dst = k[i].dst at a
      change l[i].src = k[i].src at b
      change l[i].weight = k[i].weight at c
      change l[i] = k[i]
      have ext (u v : Edit n) (d : u.dst = v.dst) (s : u.src = v.src)
          (w : u.weight = v.weight) : u = v := by
        cases u; cases v; congr
      exact ext _ _ a b c
    have v : x = y := Holds.unique _ _ s hx hy
    subst_vars; rfl

def Problem.result (x : Problem n m r) (hr : 0 < r) :=
  outcome x.G x.d x.pos hr x.w

def represents (hr : 0 < r) (x : Problem n m r) (y : Raw n) :=
  let z := x.result hr
  y.ops.length ≤ z.draws ∧
  MatrixAlgorithms.SparseFactor.run y.ops = MatrixAlgorithms.SparseFactor.run (z.ops.filterMap project) ∧
  ∀ i, y.piv i = 2 * z.diag i.succ

def implementation (n m : ℕ) (hr : 0 < r) :
    Realization (problems n m r) (factors n) (represents hr) true where
  time x := budget n m r (x.result hr)
  writes := builder.writes
  impl := {
    program := builder
    correct := by
      intro x s h
      obtain ⟨_,_,_,out,tm⟩ := builder_spec x.pos hr h
      obtain ⟨l,tab,len,eq⟩ := out.ops
      exact ⟨⟨builder.frame _ _,⟨l,fun i => 2 * (x.result hr).diag i.succ⟩,
        ⟨len,eq,fun _ => rfl⟩,tab,fun i => out.piv i (by simp)⟩,tm⟩ }

theorem within (n m : ℕ) (hr : 0 < r) :
    ComputableWithin (problems n m r) (factors n) (represents hr)
      (fun x => budget n m r (x.result hr)) true :=
  (implementation n m hr).impl.computable

end
end GraphAlgorithms.Elim.Incidence

import MatrixAlgorithms.Banked.Combinators

namespace RealRAM
noncomputable section

namespace Indexed
structure Input where
  n : ℕ
  m : ℕ
  index : Fin m → Fin n
  base : Vec n
  values : Vec m

def inputs : Layout Input where
  holds z s := s.nat 0 0 = z.n ∧ s.nat 0 1 = z.m ∧
    (∀ i, s.nat 1 i.val = (z.index i).val) ∧ Holds 1 z.base s ∧ Holds 2 z.values s
  total z := by
    refine ⟨⟨fun b i => if b = 0 then (if i = 0 then z.n else z.m)
      else pad (fun j => (z.index j).val) i,fun b => if b = 1 then pad z.base else pad z.values⟩,
      rfl,rfl,fun i => ?_,pad_val _,pad_val _⟩
    simp
  unique := by
    rintro ⟨n,m,d,x,y⟩ ⟨n',m',d',x',y'⟩ s ⟨hn,hm,hd,hx,hy⟩ ⟨hn',hm',hd',hx',hy'⟩
    have en : n = n' := hn.symm.trans hn'
    have em : m = m' := hm.symm.trans hm'
    subst n' m'
    have ed : d = d' := funext fun i => Fin.ext ((hd i).symm.trans (hd' i))
    rw [ed,Holds.unique x x' s hx hx',Holds.unique y y' s hy hy']

def gathered (a : Input) : Packed := ⟨a.m, a.base ∘ a.index⟩
def updated (a : Input) : Packed :=
  ⟨a.n,fun j => a.base j + ∑ i, if j = a.index i then a.values i else 0⟩

/-- Use the length in header slot 1 directly, without changing the caller's
header. Returning a slot-0 vector would require a charged conversion. -/
def gatheredLayout : Layout Packed where
  holds a s := s.nat 0 1 = a.n ∧ Holds 3 a.x s
  total a := ⟨⟨fun _ _ => a.n,fun _ => pad a.x⟩,rfl,pad_val _⟩
  unique := by
    rintro ⟨n,x⟩ ⟨m,y⟩ s ⟨hn,hx⟩ ⟨hm,hy⟩
    have eq : n = m := hn.symm.trans hm
    subst m
    rw [Holds.unique x y s hx hy]

def gather : Realization inputs gatheredLayout (GraphOf gathered) false where
  time a := 3 + a.m * 7
  writes := scalarBank 3
  impl := {
    program := tabulate (.load 0 (.lit 1)) 3 (.load 1 (.load 1 (.index 0)))
    correct := by
      rintro a s ⟨_,hm,d,x,_⟩
      have spec := tabulate_spec (ext := false) emptyEnv s (.load 0 (.lit 1)) 3
        (.load 1 (.load 1 (.index 0))) (a.base ∘ a.index) hm (by
          intro i t f _
          change t.scalar 1 (t.nat 1 i) = _
          rw [f.nat,d i,f.keep (by decide) x (a.index i)]
          rfl)
      obtain ⟨⟨f,z⟩,tm⟩ := spec s rfl
      exact ⟨⟨f.frame,_,rfl,(congrFun (congrFun f.nat 0) 1).trans hm,z⟩,tm⟩ }

def scatterAdd : Realization inputs (vectorLayout 1) (GraphOf updated) false where
  time a := 3 + a.m * 11
  writes := scalarBank 1
  impl := {
    program := scatter (.load 0 (.lit 1)) 1 (.load 1 (.index 0)) (.load 2 (.index 0))
    correct := by
      rintro a s ⟨hn,hm,d,x,y⟩
      obtain ⟨⟨f,z⟩,tm⟩ := scatter_spec (ext := false) emptyEnv s (.load 0 (.lit 1)) 1
        (.load 1 (.index 0)) (.load 2 (.index 0)) a.index a.values a.base hm x
        (fun i t f => ⟨(congrFun (congrFun f.nat 1) i).trans (d i),f.keep (by decide) y i⟩) s rfl
      exact ⟨⟨f.frame,_,rfl,(congrFun (congrFun f.nat 0) 0).trans hn,z⟩,tm⟩ }
end Indexed

namespace Realization
variable {X Y Z : Type} {ext : Bool} {A : Layout X} {B : Layout Y} {C : Layout Z}
  {f : X → Y} {g : X → Z}

/-- Both results must fit the caller's joint layout. The second call is
charged once and must preserve the first result. -/
def pair (p : Realization A B (GraphOf f) ext) (q : Realization A C (GraphOf g) ext)
    (out : Layout (Y × Z))
    (keep : ∀ x s t, A.holds x s → Frame p.writes s t → A.holds x t)
    (join : ∀ y z s t, B.holds y s → Frame q.writes s t → C.holds z t → out.holds (y,z) t) :
    Realization A out (GraphOf fun x => (f x,g x)) ext where
  time x := p.time x + q.time x
  writes := Region.union p.writes q.writes
  impl := {
    program := p.impl.program ;; q.impl.program
    correct := by
      intro x s h
      obtain ⟨⟨fp,_,rfl,y⟩,a⟩ := p.impl.correct x s h
      obtain ⟨⟨fq,_,rfl,z⟩,b⟩ := q.impl.correct x _ (keep x _ _ h fp)
      exact ⟨⟨fp.union fq,_,rfl,join _ _ _ _ y fq z⟩,Nat.add_le_add a b⟩ }

def project (A : Layout X) (B : Layout Y) (f : X → Y)
    (h : ∀ x s, A.holds x s → B.holds (f x) s) : Realization A B (GraphOf f) ext :=
  (Algorithm.ofHoare (T := fun _ => 0) .skip (fun x s hx => ⟨h x s hx,le_rfl⟩)).realize

def sum (u o : ℕ) (ne : u ≠ o) :
    Realization (vectorLayout u) (scalarLayout o) (GraphOf fun a => ∑ i, a.x i) false where
  time a := 3 + (3 + a.n * 9)
  writes := scalarBank o
  impl := {
    program := reduceSum (.load 0 (.lit 0)) o (.load u (.index 0))
    correct := by
      rintro a s ⟨hn,hx⟩
      obtain ⟨⟨f,v⟩,tm⟩ := reduce_spec (ext := false) s (.load 0 (.lit 0)) o
        (.load u (.index 0)) a.x (fun t f => (congrFun (congrFun f.nat 0) 0).trans hn)
        (fun i t f => f.keep ne hx i) s rfl
      exact ⟨⟨f.frame,_,rfl,v⟩,tm⟩ }

end Realization
end
end RealRAM

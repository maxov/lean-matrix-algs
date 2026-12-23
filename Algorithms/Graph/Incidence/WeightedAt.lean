import Algorithms.Graph.Incidence.Endpoints

/-! Multiply an edge column by the signed or unsigned incidence
applied to a vertex vector. All four input slices may be separate. -/
noncomputable section
namespace GraphAlgorithms.Edges
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m w r c p v q : ℕ} {G : Graph n m} {x : Vec n} {s : D}

def weightedArgs (m r c v q p : ℕ) : Block :=
  .seq (.op (.const 1 (.word 1))) <| .seq (.op (.const 2 (.word m))) <|
  .seq (.op (.const 7 (.word r))) <| .seq (.op (.const 5 (.word c))) <|
  .seq (.op (.const 6 (.word v))) <| .seq (.op (.const 12 (.word q))) (.op (.const 4 (.word p)))

def weightedAt (sign : Sign) (m r c v q p : ℕ) : Block :=
  .seq (weightedArgs m r c v q p) (update (weighted sign 7 5))

theorem weightedArgs_spec (rows : Indices s r G.src) (cols : Indices s c G.dst)
    (data : Holds s v G.weight) (vec : Holds s q x)
    (hr : r+m ≤ p) (hc : c+m ≤ p) (hv : v+m ≤ p) (hq : q+n ≤ p) (one : 1 < 2^w)
    (room : p < 2^w) :
  ∃ d, Exec w (weightedArgs m r c v q p) s d 7 ∧
    Table G x w r c v q p d ∧ d.mem = s.mem := by
  refine ⟨_,thenDo 6 (exec_word one) <| thenDo 5 (exec_word (by omega : m < 2^w)) <|
    thenDo 4 (exec_word (by omega : r < 2^w)) <| thenDo 3 (exec_word (by omega : c < 2^w)) <|
    thenDo 2 (exec_word (by omega : v < 2^w)) <|
    thenDo 1 (exec_word (by omega : q < 2^w)) (exec_word (by omega : p < 2^w)),
    ⟨⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩,⟨rows,cols,data⟩,vec,hr,hc,hv,hq,by omega⟩,rfl⟩

theorem weightedAt_spec (sign : Sign) (rows : Indices s r G.src) (cols : Indices s c G.dst)
    (data : Holds s v G.weight) (vec : Holds s q x)
    (hr : r+m ≤ p) (hc : c+m ≤ p) (hv : v+m ≤ p) (hq : q+n ≤ p) (one : 1 < 2^w)
    (room : p+m < 2^w) :
    ∃ t, Exec w (weightedAt sign m r c v q p) s t (17*m+10) ∧
      Holds t p (fun e => G.weight e * sign.apply (x (G.src e)) (x (G.dst e))) ∧
      Outside s t p m := by
  obtain ⟨d,init,tab,mem⟩ := weightedArgs_spec (G := G) rows cols data vec hr hc hv hq one (by omega)
  obtain ⟨t,run,_,out,_,keep⟩ := update_spec (b := 12) (element := weighted sign 7 5)
    (v := fun e => G.weight e * sign.apply (x (G.src e)) (x (G.dst e)))
    tab.ptr.toBounds tab.ptr.dest (by omega : m < 2^w) room.le (by cases sign <;> rfl) (by
      intro i u h
      have a := tab.keep h.keep h.rest
      obtain ⟨e,go,_,val,idx,k,eq⟩ := weighted_spec sign a i h.idx a.ptr.rows a.ptr.cols
        (by decide) (a.edges.row i) (a.edges.col i) hr hc
      exact ⟨e,go,val,idx,k,eq⟩)
  rw [show 17*m+10 = 7+(1+(m*(12+3+2)+2)) by omega]
  exact ⟨t,init.seq run,out,fun j hj => (keep j hj).trans (congrFun mem j)⟩

end GraphAlgorithms.Edges

import GraphAlgorithms.Quantile
import GraphAlgorithms.Banked.Graph
import RealRAM.Layouts

namespace GraphAlgorithms.Quantile
open RealRAM
noncomputable section

structure Output where
  n : ℕ
  t : Elim.Tape n

def inputs : Layout Input where
  holds a s := s.nat 8 0 = a.n ∧ s.nat 8 1 = Nat.clog 2 a.n ∧
    Holds 9 a.w s ∧ Holds 10 a.u s ∧ Holds 11 a.v s
  total a := by
    refine ⟨⟨fun _ i => if i = 0 then a.n else Nat.clog 2 a.n,
      fun b => if b = 9 then pad a.w else if b = 10 then pad a.u else pad a.v⟩,
      rfl,rfl,pad_val _,pad_val _,pad_val _⟩
  unique := by
    rintro ⟨n,w,u,v,_,_,_⟩ ⟨m,x,y,z,_,_,_⟩ s ⟨hn,_,hw,hu,hv⟩ ⟨hm,_,hx,hy,hz⟩
    have eq : n = m := hn.symm.trans hm
    subst m
    have := Holds.unique _ _ s hw hx
    have := Holds.unique _ _ s hu hy
    have := Holds.unique _ _ s hv hz
    subst_vars
    rfl

def outputs : Layout Output where
  holds o s := s.nat 8 0 = o.n ∧ ∀ i : Fin o.n,
    s.nat 14 i = (o.t i).1.val ∧ s.nat 15 i = (o.t i).2.val
  total o := by
    refine ⟨⟨fun b i => if b = 8 then o.n else if b = 14 then
      pad (fun j => (o.t j).1.val) i else pad (fun j => (o.t j).2.val) i,fun _ _ => 0⟩,
      rfl,fun i => ?_⟩
    simp
  unique := by
    rintro ⟨n,f⟩ ⟨m,g⟩ s ⟨hn,hf⟩ ⟨hm,hg⟩
    have eq : n = m := hn.symm.trans hm
    subst m
    have same : f = g := funext fun i => Prod.ext
      (Fin.ext ((hf i).1.symm.trans (hg i).1)) (Fin.ext ((hf i).2.symm.trans (hg i).2))
    rw [same]

end
end GraphAlgorithms.Quantile

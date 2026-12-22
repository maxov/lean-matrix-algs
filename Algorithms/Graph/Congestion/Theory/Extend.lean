import Algorithms.Graph.Congestion.Theory.SendPhase

/-! At a root without absorption, inspect the first unlinked edge.
Its head either leads back to the same root or allows a new link. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset Classical DynamicForest
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {f : E → ℝ} {F : Finset E} {s t : V} {D : V → V → Prop}
  {w : ℕ}
variable {a : Engine V E} {b : Index V} {L : V → V → Prop} {i : ℕ}
  {xs : List V} {e : E} {es : List E}

def extendStep (a : Engine V E) (b : Index V) (w n : ℕ) (t u v : V)
    (e : E) (i : ℕ) : EngineStep V E :=
  let limit := |a.pool.value e|
  if v = t then
    let z := subtractPath b w n u limit
    ⟨{a with index := z.index,pool := a.pool.cancel t e z.amount},
      none,z.removed.length,i+z.splices⟩
  else
    let (c,k) := weightedLink b w n t u limit
    ⟨{a with index := c,pool := a.pool.remove t},none,0,i+k⟩

theorem Running.extend (ok : G.Running a f F D) (size : Fintype.card V < 2^w)
    (hs : 0 < a.supply s) (reach : G.follows f F s t) (rt : G.root f F t)
    (ht : ¬0 < a.sink t) (hd : a.pool.queues t = e::es)
    (index : G.Indexed f F b L) (fee : i + G.debt f F L ≤ G.debt f F D + 2*(1+2*w)) :
    let u := G.headAt a.pool.value e
    G.Advances a f F D w (extendStep a b w (Fintype.card V) t u (G.query f F u).1 e i) := by
  obtain ⟨⟨ne,off⟩,out,val⟩ := ok.queues.head hd
  subst t
  have dir : G.headAt a.pool.value e = G.headAt f e := by simp [headAt,val]
  let u := G.headAt f e
  let g := (G.query f F u).2
  obtain ⟨p,ru,⟨B,loop⟩,tree⟩ := ok.forest.query u
  simp only [dir,extendStep,val]
  split
  next eq =>
    change (G.query f F u).1 = _ at eq
    change G.Along f u (G.query f F u).1 B g at loop
    rw [eq] at loop
    have zero : g e = 0 := by_contra fun nz => off (tree ((mem_live _ _).mpr nz))
    let q := pathAmount f g |f e|
    let j := loopFlow f g e q
    have cancel := loop.cancel ne zero
    rw [min_self] at cancel
    obtain ⟨qp,pay,lt⟩ := cancel
    have rest (v) : a.supply v - a.sink v ≤ G.net (f-j) v := by
      have eq : G.net (f-j) + G.net j = G.net f := by rw [← net_add,sub_add_cancel]
      rw [show G.net j = 0 from loop.loop_net _,add_zero] at eq
      rw [eq]
      exact ok.le v
    have sat : pending a.supply a.sink (f-j) < pending a.supply a.sink f := Nat.add_lt_add_left lt _
    have drop := credit_drop (j := j) ok.forest.sub pay sat
    have same (x) (m : x ∈ F) : j x = q*g x := by
      have nx : x ≠ e := fun e => off (e ▸ m)
      simp [j,loopFlow,nx]
    obtain ⟨amount,count,_,P,next,cost⟩ :=
      index.subtract ok.forest size (G.headAt f e) (abs_pos.mpr ne) (j := j) pay same
    rw [amount,count]
    refine ⟨by simp,f-j,F ∩ live (f-j),P,
      ⟨ok.forest.retain pay,next,ok.queues.cancel hd tree pay,ok.list,rest,ok.hb,ok.hr⟩,
      ?_,splice_fee fee cost,sat.le,?_⟩
    · change credit a.supply a.sink (f-j) (F ∩ live (f-j)) < credit a.supply a.sink f F
      omega
    exact fun _ _ run => .cancel hs reach rt ht ne rfl loop tree qp pay lt run
  next distinct =>
    have dis : ¬G.follows f F u (G.tailAt f e) :=
      fun r => distinct (ok.forest.same_root p r ru rt)
    have step := ok.forest.link ne rt dis
    obtain ⟨P,next,cost⟩ := index.link step off size
    have drop := credit_link (b := a.supply) (r := a.sink) ok.forest.sub ne off
    refine ⟨by simp,f,insert e F,P,⟨step,next,ok.queues.link hd,ok.list,ok.le,ok.hb,ok.hr⟩,
      drop,?_,le_rfl,fun _ _ run => .link hs reach rt ht ne rfl dis run⟩
    simp only [debt,Nat.add_zero,Nat.one_mul] at fee ⊢
    omega

end GraphAlgorithms.Congestion.Network

import Algorithms.Graph.Congestion.Theory.MachineState

/-! A root with positive absorption ends the current path. Use the
indexed subtraction to send to it and retain the updated tables. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open Finset Classical DynamicForest
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
  {G : Network V E} {f : E → ℝ} {F : Finset E} {s t : V} {D : V → V → Prop}
  {w : ℕ}
variable {a : Engine V E} {b : Index V} {L : V → V → Prop} {i : ℕ}
  {xs : List V} {e : E} {es : List E}

def sendStep (a : Engine V E) (b : Index V) (w n : ℕ) (s t : V) (xs : List V)
    (i : ℕ) : EngineStep V E :=
  let z := subtractPath b w n s (min (a.supply s) (a.sink t))
  let q := z.amount
  ⟨⟨debit a.supply s q,debit a.sink t q,popSupply a.supply s xs q,z.index,a.pool⟩,
    some (s,t,q),z.removed.length,i+z.splices⟩

omit [DecidableEq V] [Fintype V] [Fintype E] in
theorem splice_fee {c x y z j : ℕ} (first : i+y ≤ x+2*(1+2*w))
    (last : j+z ≤ y+(2+3*c)*(1+3*w)) :
    i+j+z ≤ x+(1+c)*(4*(1+3*w)) := by
  rw [Nat.add_mul,Nat.mul_assoc 3,mul_comm 3 (c*_)] at last
  rw [Nat.add_mul,mul_left_comm c]
  omega

theorem Running.send (ok : G.Running a f F D) (size : Fintype.card V < 2^w)
    (active : a.active = s::xs) (hs : 0 < a.supply s)
    (index : G.Indexed f F b L) (ht : 0 < a.sink t) (root : t = (G.query f F s).1)
    (fee : i + G.debt f F L ≤ G.debt f F D + 2*(1+2*w)) :
    G.Advances a f F D w (sendStep a b w (Fintype.card V) s t xs i) := by
  subst t
  let t := (G.query f F s).1
  let g := (G.query f F s).2
  let k := min (a.supply s) (a.sink t)
  let q := pathAmount f g k
  let j := fun u => q*g u
  obtain ⟨_,rt,⟨A,path⟩,sub⟩ := ok.forest.query s
  obtain ⟨pos,bl,rl,net,pay,lt⟩ := path.peel hs ht
  obtain ⟨eq,count,_,P,next,cost⟩ :=
    index.subtract ok.forest size s (lt_min hs ht) (j := j) pay (fun _ _ => rfl)
  have queues := ok.queues.send (j := j) (by
    intro u off
    have zero : g u = 0 := by
      by_contra ne
      exact off (sub ((mem_live _ _).mpr ne))
    simp [j,zero])
  have sources := ok.list
  rw [active] at sources
  have rest (v) : debit a.supply s q v - debit a.sink t q v ≤ G.net (f-j) v := by
    have eq : G.net (f-j) + G.net j = G.net f := by rw [← net_add,sub_add_cancel]
    rw [← sub_eq_of_eq_add eq.symm,show G.net j = pair s t q from net]
    simp only [debit,Pi.sub_apply,pair]
    linarith [ok.le v]
  have drop := credit_drop (j := j) (b := a.supply) (r := a.sink)
    (b' := debit a.supply s q) (r' := debit a.sink t q) ok.forest.sub pay lt
  simp only [sendStep,eq,count]
  refine ⟨?_,f-j,F ∩ live (f-j),P,
    ⟨ok.forest.retain pay,next,queues,sources.pop q,rest,debit_nn ok.hb bl,debit_nn ok.hr rl⟩,
    ?_,splice_fee fee cost,lt,?_⟩
  · simp; exact pos
  · change credit (debit a.supply s q) (debit a.sink t q) (f-j) (F ∩ live (f-j)) <
      credit a.supply a.sink f F
    omega
  exact fun _ _ run => .send hs ht rt path sub pos bl rl pay lt run

end GraphAlgorithms.Congestion.Network

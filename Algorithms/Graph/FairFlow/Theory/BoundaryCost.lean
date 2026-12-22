import Algorithms.Graph.FairFlow.Theory.Dimensions

/-! Costs of reading all test boundaries, including the singleton used
to seed the fair solver. The first b+1 levels are inherited, one is
reserved for the hubs, and one for the singleton. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
variable {V E I : Type} [DecidableEq V] [Fintype V] [Fintype E] [Fintype I]
  {G : Network V E} {C : I → Finset V} {N n l w b : ℕ}

def boundaryCost (_G : Network V E) (l : ℕ) := 15+l*(Fintype.card E*22+6)

def boundaryRate (b : ℕ) := 15+(b+3)*28

omit [DecidableEq V] in
theorem Dimensions.boundaryCost (h : G.Dimensions C N) (b : ℕ) :
    G.boundaryCost (b+3) ≤ boundaryRate b*N := by
  have := h.edges
  have := h.pos
  have le := Nat.mul_le_mul_left (b+3) (show Fintype.card E*22+6 ≤ 28*N by omega)
  rw [Network.boundaryCost,boundaryRate,Nat.add_mul 15,Nat.mul_assoc]
  omega

def testTime (G : Network V E) (C : I → Finset V) (levels : ℕ) :=
  G.boundaryCost levels+41+4*Fintype.card I+22*Fintype.card E+44*testEntries C

def forestTime (_G : Network V E) := 66+38*Fintype.card V+41*Fintype.card E

def ownerTime (_G : Network V E) (levels : ℕ) := 26+3*(levels*(Fintype.card V*10+7))

def pairTime (C : I → Finset V) := 112+72*testEntries C

def buildTime (G : Network V E) (C : I → Finset V) (levels : ℕ) :=
  G.forestTime + (G.ownerTime levels + (pairTime C + G.testTime C levels))

def buildCost (G : Network V E) (C : I → Finset V) (b : ℕ) := G.buildTime C (b+3)

omit [DecidableEq V] in
theorem buildTime_le (G : Network V E) (C : I → Finset V) (depth : l ≤ b+3) :
    G.buildTime C l ≤ G.buildCost C b := by
  have := Nat.mul_le_mul_right (Fintype.card E*22+6) depth
  have := Nat.mul_le_mul_right (Fintype.card V*10+7) depth
  unfold buildCost buildTime ownerTime testTime boundaryCost
  omega

def buildRate (b : ℕ) := boundaryRate b+(b+3)*51+466

omit [DecidableEq V] in
theorem Dimensions.buildCost (h : G.Dimensions C N) (b : ℕ) :
    G.buildCost C b ≤ buildRate b*N := by
  have := h.boundaryCost b
  have := h.pos
  have := h.rows
  have := h.entries
  have := h.edges
  have := h.vertices
  have le := Nat.mul_le_mul_left (b+3) (show Fintype.card V*10+7 ≤ 17*N by omega)
  rw [Network.buildCost,buildTime,testTime,pairTime,forestTime,ownerTime,buildRate,
    Nat.add_mul _ _ N,Nat.add_mul _ _ N,Nat.mul_assoc _ 51,Nat.mul_left_comm (b+3) 51]
  rw [Nat.mul_left_comm (b+3) 17] at le
  omega

omit [DecidableEq V] in
theorem Dimensions.boundaryRoom (h : G.Dimensions C N) (room : 16*N < 2^w)
    (num : n ≤ Fintype.card I+1) (levels : l ≤ b+3) :
    Fintype.card V+1 < 2^(w+b+1) ∧
      6+n+Fintype.card E*3+l*(Fintype.card V+1) < 2^(w+b+1) := by
  have := h.vertices
  have := h.edges
  have := h.rows
  have := h.pos
  have top := Nat.lt_two_pow_self (n := b)
  have big := Nat.mul_le_mul_right N (show 1 ≤ 2^b by omega)
  have le := Nat.mul_le_mul (show l ≤ 4*2^b by omega)
    (show Fintype.card V+1 ≤ 2*N by omega)
  rw [show 4*2^b*(2*N) = 8*(2^b*N) by ring] at le
  have wide := Nat.mul_lt_mul_of_pos_left room (Nat.two_pow_pos b)
  rw [show 2^b*(16*N) = 16*(2^b*N) by ring] at wide
  rw [pow_succ,pow_add,Nat.mul_comm (2^w)]
  omega

end GraphAlgorithms.Congestion.Network

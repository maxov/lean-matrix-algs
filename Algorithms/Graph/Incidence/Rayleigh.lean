import Algorithms.Graph.Incidence.EnergyAt
import Algorithms.Machine.Algebraic.Winner

/-! Compute the numerator and denominator of a graph Rayleigh
quotient without dividing. The two scalars can also test the zero case. -/
noncomputable section
namespace GraphAlgorithms.Edges
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m w r c p v q : ℕ} {G : Graph n m} {x : Vec n} {s : D}

def normArgs (n q : ℕ) : Block :=
  .seq (.op (.copy 7 11)) <| .seq (.op (.const 1 (.word 1))) <|
  .seq (.op (.const 2 (.word n))) <| .seq (.op (.const 4 (.word q))) (.op (.const 5 (.word q)))

def rayleighAt (n m r c v q p : ℕ) : Block :=
  .seq (energyAt m r c v q p) (.seq (normArgs n q) dot)

theorem rayleighAt_spec (rows : Indices s r G.src) (cols : Indices s c G.dst)
    (data : Holds s v G.weight) (vec : Holds s q x)
    (hr : r+m ≤ p) (hc : c+m ≤ p) (hv : v+m ≤ p) (one : 1 < 2^w)
    (hq : q+n ≤ p) (room : p < 2^w) :
    ∃ t, ExecWithin w (rayleighAt n m r c v q p) s t (17*m+9*n+20) ∧
      t.regs 7 = .inr (G.energy x) ∧ t.regs 11 = .inr (dotProduct x x) ∧
      t.regs 1 = .inl 1 ∧ t.mem = s.mem := by
  obtain ⟨d,run,en,mem⟩ := energyAt_spec (G := G) rows cols data vec
    hr hc hv hq one room
  have args : ∃ u, Exec w (normArgs n q) d u 5 ∧ Bounds u n ∧ u.regs 7 = .inr (G.energy x) ∧
      u.regs 4 = .inl q ∧ u.regs 5 = .inl q ∧ u.mem = s.mem := by
    exact ⟨_,thenDo 4 (exec_realCopy en) <| thenDo 3 (exec_word one) <|
      thenDo 2 (exec_word (by omega : n < 2^w)) <|
      thenDo 1 (exec_word (by omega : q < 2^w)) (exec_word (by omega : q < 2^w)),
      ⟨rfl,rfl⟩,rfl,rfl,rfl,mem⟩
  obtain ⟨u,prep,h,a,b,c',eq⟩ := args
  have input : Holds u q x := fun i => (congrFun eq _).trans (vec i)
  obtain ⟨t,go,val,keep,rest⟩ := dot_spec h b c' (by omega : n < 2^w) (hq.trans room.le) (hq.trans room.le) input input
  exact ⟨t,(run.seq (prep.within.seq go)).mono (by omega),(keep 7 (by decide)).trans a,
    val,(keep 1 (by decide)).trans h.one,rest.trans eq⟩

def rayleigh (n m r c v q : ℕ) : Block :=
  .seq (energyAt m r c v q (q+n)) (.seq (normArgs n q) dot)

theorem rayleigh_spec (rows : Indices s r G.src) (cols : Indices s c G.dst)
    (data : Holds s v G.weight) (vec : Holds s q x)
    (hr : r+m ≤ q) (hc : c+m ≤ q) (hv : v+m ≤ q) (one : 1 < 2^w)
    (room : q+n < 2^w) :
    ∃ t, ExecWithin w (rayleigh n m r c v q) s t (17*m+9*n+20) ∧
      t.regs 7 = .inr (G.energy x) ∧ t.regs 11 = .inr (dotProduct x x) ∧
      t.regs 1 = .inl 1 ∧ t.mem = s.mem := by
  exact rayleighAt_spec (G := G) rows cols data vec (by omega) (by omega) (by omega) one le_rfl room

end GraphAlgorithms.Edges

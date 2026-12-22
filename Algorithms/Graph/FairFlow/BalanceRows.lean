import Algorithms.Machine.Record.FieldAt
import Algorithms.Graph.FairFlow.ForestRecords
import Algorithms.Graph.FairFlow.BalanceStep
import Algorithms.Graph.FairFlow.RegionColumn
import Algorithms.Machine.Record.Gather

/-! Select nonzero balance rows in vertex order. Both passes share
their input columns and may be composed as record writers. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] {A W L C : Finset V}
    {w p q z r lo hi : ℕ} {s : D} {d : V → ℝ}
local notation "N" => Fintype.card V
local notation "base" => leafBase N (pathWidth V)
local notation "rows" => vertexOrder A

def balanceMass (supply : Bool) (W C L : Finset V) (d : V → ℝ) :=
  if supply then leftMass (W \ C) L d else masked ((W \ C) \ L) d

omit [Fintype V] in
theorem balanceMass_eq (supply : Bool) (W C L : Finset V) (d : V → ℝ) (v : V) :
    balanceValue supply (d v) (if v ∈ C then 1 else 0) (if v ∈ L then 1 else 0)
      (if v ∈ W then 1 else 0) = balanceMass supply W C L d v := by
  cases supply <;> by_cases hw : v ∈ W <;> by_cases hc : v ∈ C <;> by_cases hl : v ∈ L <;>
    simp [balanceValue,balanceMass,leftMass,masked,hw,hc,hl,div_eq_mul_inv]

structure BalanceColumns (A W C L : Finset V) (d : V → ℝ) (p q z r : ℕ) (s : D) : Prop where
  one : s.regs 1 = .inl 1
  len : s.regs 2 = .inl A.card
  active : s.regs 5 = .inl z
  cut : s.regs 6 = .inl q
  mass : s.regs 7 = .inl p
  unit : s.regs 8 = .inr 1
  start : s.regs 9 = .inl base
  stride : s.regs 10 = .inl 2
  zero : s.regs 11 = .inr 0
  side : s.regs 22 = .inl r
  weights : OutputsSlice s.mem p (Traversal.column A d)
  mask : OutputsSlice s.mem z (flags A W)
  removed : OutputsSlice s.mem q (flags A C)
  selected : OutputsSlice s.mem r (flags A L)

def balanceRows (supply : Bool) : Block :=
  Record.gather 3 2 4 1 [17,12] (balanceStep supply) (.test .eq ![12,11])

theorem column_cell {mem : ℕ → ℕ ⊕ ℝ} (h : OutputsSlice mem p (Traversal.column A d))
    (i : Fin (rows).length) : mem (p+i.val) = .inr (d ((rows).get i)) := by
  rw [Traversal.column_eq] at h
  exact Record.mapAt h i

theorem balanceRows_spec [Fintype E] [DecidableEq E] (G : Network V E)
    (supply : Bool) (sub : W ⊆ A)
    (md : p+A.card ≤ lo) (mx : q+A.card ≤ lo) (my : r+A.card ≤ lo) (mu : z+A.card ≤ lo)
    (wide : hi < 2^w) (ord : lo ≤ hi) (two : 2 < 2^w) (fit : base+2*A.card < 2^w) :
    Record.Writer w 4 lo hi (BalanceColumns A W C L d p q z r) (balanceRows supply)
      (Extractor.balanceData (forestLayout G A) (balanceMass supply W C L d)) (1+(A.card*26+2)) := by
  let m := balanceMass supply W C L d
  have inside : live m ⊆ A := by
    intro v hv
    by_contra h
    have out : v ∉ W := fun h' => h (sub h')
    cases supply <;> simp [m,balanceMass,leftMass,masked,out,mem_live] at hv
  have len : (rows).length = A.card := by simpa using (vertexOrder_perm A).length_eq
  have addr (i : Fin (rows).length) : base+2*i.val < 2^w := by omega
  rw [balance_records _ _ _ inside]
  let isLive := fun v => decide (m v ≠ 0)
  let entry := fun i : Fin (rows).length => leafRecord base i.val (m ((rows).get i))
  have run := Record.gather_spec (lo := lo) (idx := 3) (len := 2) (ptr := 4) (one := 1)
    (is := [17,12]) (body := balanceStep supply) (drop := .test .eq ![12,11]) (b := 18)
    (isLive ∘ (rows).get) entry (fun _ => rfl)
    (fun i _ => by simp [entry,leafRecord,Record.Valid,admissible,addr])
    (by decide) (by decide) (by decide) (by omega) wide
    (BalanceColumns A W C L d p q z r) [1,2,5,6,7,8,9,10,11,22]
    (fun _ h => ⟨by rw [len]; exact h.len,h.one⟩) (by decide) (by decide)
    (by cases supply <;> rfl) (by
      intro s t h reg mem
      refine ⟨(reg _ (by decide)).trans h.one,(reg _ (by decide)).trans h.len,
        (reg _ (by decide)).trans h.active,(reg _ (by decide)).trans h.cut,
        (reg _ (by decide)).trans h.mass,(reg _ (by decide)).trans h.unit,
        (reg _ (by decide)).trans h.start,(reg _ (by decide)).trans h.stride,
        (reg _ (by decide)).trans h.zero,(reg _ (by decide)).trans h.side,
        Record.keepSlice h.weights ?_,Record.keepSlice h.mask ?_,
        Record.keepSlice h.removed ?_,Record.keepSlice h.selected ?_⟩
      all_goals intro i _ g; simp only [flags,Traversal.column_length] at g; exact mem i (by omega)) (by
      intro i s h cur
      obtain ⟨t,go,next,mem,key,val⟩ := balanceStep_spec supply cur h.one h.unit h.start h.stride
        h.mass h.cut h.side h.active (column_cell h.weights i) (column_cell h.removed i)
        (column_cell h.selected i) (column_cell h.mask i)
        (by omega) (by omega) (by omega) (by omega) (by omega) two (addr i)
      rw [balanceMass_eq] at val
      refine ⟨t,go,next,mem,?_,fun _ => by simp [entry,m,leafRecord,key,val]⟩
      have eq := eq_eval w val ((Frame.saved go 11 (by cases supply <;> rfl)).trans h.zero)
      simpa [isLive,m] using eq)
  rw [show 1+((rows).length*(18+(2*([17,12] : List Reg).length+2)+2)+2) =
    1+(A.card*26+2) by rw [len]; rfl] at run
  exact run

end GraphAlgorithms.Congestion.Network.Regional

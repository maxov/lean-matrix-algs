import Algorithms.Graph.Electrical.Flow

namespace GraphAlgorithms.Electrical
open MatrixAlgorithms MatrixAlgorithms.Kernel LapMatrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n m w p : ℕ} {s t : D} {G : Graph n m} {x y : Vec n} {S : Finset (Fin n)}

def term : Block :=
  .seq (.op (.alu .sub 10 ![8,9])) (.op (.alu .mul 8 ![8,10]))

theorem term_spec : Binary term (fun a b => a*(a-b)) 2 := by
  refine ⟨rfl,?_⟩
  intro w s u v a b
  have sub := exec_sub (w := w) (dst := 10) a b
  have mul := exec_mul (s := s.set 10 (.inr (u-v))) (w := w) (a := 8) (b := 10)
    (dst := 8) (x := u) (y := u-v) a rfl
  refine ⟨_,sub.seq mul,rfl,?_,fun _ _ => rfl⟩
  intro i h
  simp at h
  simp [Data.set,h]

def writeMass : Block :=
  .seq (.op (.copy 2 14)) <| .seq (.op (.copy 4 15)) <| .seq (.op (.copy 5 12)) <|
  .seq (reduce (.seq (pair 4) term)) (.op (.store 18 11))

theorem writeMass_spec (h : OutputRegs n m p s)
    (input : Holds s (COO.width m) x) (voltage : Holds s (p+1) y)
    (sep : stop n m ≤ p) (room : mass p n m < 2^w) :
    ∃ t, ExecWithin w writeMass s t (10*n+8) ∧ t.regs 16 = .inl p ∧
      t.regs 0 = s.regs 0 ∧ t.mem (mass p n m) = .inr (dotProduct x (x-y)) ∧
      Outside s t (mass p n m) 1 := by
  unfold stop at sep
  have off : mass p n m = p+1+n+1+m := rfl
  have fit : n < 2^w := by omega
  have first := exec_copy (dst := 2) h.rows fit
  let d := s.set 2 (.inl n)
  have second := exec_copy (s := d) (a := 15) (dst := 4)
    h.rhs (by omega : COO.width m < 2^w)
  let e := d.set 4 (.inl (COO.width m))
  have third := exec_copy (s := e) (a := 12) (dst := 5) h.volt (by omega : p+1 < 2^w)
  let u := e.set 5 (.inl (p+1))
  obtain ⟨v,run,sum,keep,mem⟩ := reducePair_spec (s := u) (x := x) (y := y)
    (p := COO.width m) (q := p+1) term_spec ⟨h.one,rfl⟩ rfl rfl fit (by omega) (by omega)
    (fun i => input i) (fun i => voltage i)
  have ptr : v.regs 18 = .inl (mass p n m) := (keep 18 (by decide)).trans h.total
  have store := Exec.store (x := v) (k := w) (addr := 18) (src := 11) (a := mass p n m)
    (by simp [real,model,Cslib.GenericRAM.Algebraic.address,ptr,room]) (by simp [real,model,admissible,sum])
  rw [sum] at store
  refine ⟨_,(first.within.seq (second.within.seq (third.within.seq
    (run.seq store.within)))).mono (by omega),(keep 16 (by decide)).trans h.ret,
    (keep 0 (by decide)).trans rfl,?_,?_⟩
  · simp [Data.write,dotProduct]
  · intro i hi
    exact (Function.update_of_ne (show i ≠ mass p n m by omega) _ _).trans (congrFun mem _)

structure Measured (G : Graph n m) (S : Finset (Fin n)) (p : ℕ) (s : D) : Prop where
  voltage : Elimination.Solution (P G *ᵥ Cut.indicator S) p s
  len : s.mem (flow p n) = .inl m
  current : Holds s (flow p n+1) (Electrical.current G S)
  amount : s.mem (mass p n m) = .inr (outflow G S (Electrical.current G S))

def measure : Block := .seq writeFlow writeMass

theorem measure_spec (zero : s.regs 0 = .inl 0) (data : stored G (Cut.indicator S) s)
    (h : Elimination.Solution (P G *ᵥ Cut.indicator S) p s)
    (sep : stop n m ≤ p) (room : mass p n m < 2^w) :
    ∃ t, ExecWithin w measure s t (17*m+10*n+28) ∧ t.regs 0 = .inl 0 ∧
      Measured G S p t ∧ Outside s t (flow p n) (1+m+1) := by
  obtain ⟨d,run,regs,cur,frame⟩ := writeFlow_spec zero data h sep room
  have base : COO.width m+n ≤ p := sep
  have len : flow p n = p+1+n := rfl
  have off : mass p n m = flow p n+1+m := rfl
  obtain ⟨t,acc,ptr,z,val,last⟩ := writeMass_spec regs (x := Cut.indicator S)
    (y := P G *ᵥ Cut.indicator S) (fun i => (frame _ (by omega)).trans ((unpack data).2.2.2 i))
    (fun i => (frame _ (by omega)).trans (h.data i)) sep room
  have rest : Outside s t (flow p n) (1+m+1) := fun i hi =>
    (last _ (by omega)).trans (frame _ (by omega))
  refine ⟨_,(run.within.seq acc).mono (by omega),z.trans ((Frame.saved run.within 0
    (by decide)).trans zero),⟨⟨ptr,(rest _ (by omega)).trans h.len,
      fun i => (rest _ (by omega)).trans (h.data i)⟩,(last _ (by omega)).trans regs.len,
      fun i => (last _ (by omega)).trans (cur i),?_⟩,rest⟩
  rw [outflow, divergence, ← indicator_dot]
  exact val

end
end GraphAlgorithms.Electrical

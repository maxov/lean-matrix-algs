module
public import Algorithms.Machine.Algebraic.Spill.Memory
public import Algorithms.Machine.RAM.Prefix
public import Algorithms.Machine.Algebraic.Scan

/-! Exchange two equal, disjoint ranges of RAM. Addresses stored as
values keep their original meaning. Only actual loads and stores
will use translated addresses. -/
@[expose] public section
namespace RAMLib.Algebraic.Exchange
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
local notation "M" => model K less
variable {w r p q k j n : ℕ} {x y : Data (model K less) r} {s t : Data (model K less) (r+1)}
variable {a : Fin r}

def atIndex (p q k j : ℕ) :=
  if j < q then if j < p then j else if j < p+k then j+(q-p) else j
  else if j < q+k then j-(q-p) else j

theorem reverse (sep : p+k ≤ q) (j : ℕ) : atIndex p q k (atIndex p q k j) = j := by
  unfold atIndex
  split_ifs <;> omega

theorem bound (room : q+k < 2^w) (fit : j < 2^w) :
    atIndex p q k j < 2^w := by
  unfold atIndex
  split_ifs <;> omega

abbrev low (r : ℕ) := Registers.initial (Nat.le_succ r)

structure Holds (p q k : ℕ) (x : Data M r) (s : Data M (r+1)) : Prop where
  regs : ∀ i, s.regs (low r i) = x.regs i
  mem : ∀ j, s.mem (atIndex p q k j) = x.mem j

theorem Holds.tmp (h : Holds p q k x s) (v : ℕ ⊕ K) :
    Holds p q k x (s.set (Fin.last r) v) :=
  ⟨fun i => (Function.update_of_ne (by simp [low,Registers.initial,Fin.ext_iff]; omega) _ _).trans
    (h.regs i),h.mem⟩

theorem Holds.put (h : Holds p q k x s) (a : Fin r) (v : ℕ ⊕ K) :
    Holds p q k (x.set a v) (s.set (low r a) v) := by
  refine ⟨fun i => ?_,h.mem⟩
  by_cases eq : i = a
  · simp [Data.set,eq]
  simp [Data.set,eq,h.regs]

theorem Holds.write (h : Holds p q k x s) (sep : p+k ≤ q) (j : ℕ) (v : ℕ ⊕ K) :
    Holds p q k (x.write j v) (s.write (atIndex p q k j) v) := by
  refine ⟨h.regs,fun i => ?_⟩
  have inj : Function.Injective (atIndex p q k) := Function.LeftInverse.injective (reverse sep)
  by_cases eq : i = j
  · simp [Data.write,eq]
  simp [Data.write,eq,inj.eq_iff,h.mem]

end RAMLib.Algebraic.Exchange

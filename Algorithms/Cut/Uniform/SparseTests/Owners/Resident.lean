import Algorithms.Cut.Uniform.SparseTests.Owners.Opening
import Algorithms.Machine.Record.Fold

/-! A fixed scratch reservation for a data-dependent number of tests.
The selected test and the dense and sparse tables are all live on exit. -/
noncomputable section
namespace UniformCut.SparseTests.Owners
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {w v : ℕ} {s : D} {a : Input} {u : Vec a.m}
local notation "P" => start a.n a.m a.k
local notation "B" => limit a.n a.m a.k
local notation "Z" => List.length (pairs a)

def ceiling (n m k : ℕ) := limit n m k + (m+k*n)+(k*n+1)
def budget (n m k : ℕ) := 40*(k*n)+30*(m*(k+1))+46

def selectTest (n m k v : ℕ) : Block :=
  .seq (opening n m k v (limit n m k)) (.op (.copy 19 11))

def Selected (a : Input) (u : Vec a.m) (s : D) :=
  ∃ ne : 0 < a.q, s.regs 8 = .inl (Order.firstMin (expansions a u) ne).val ∧
    s.regs 19 = .inr (expansions a u (Order.firstMin (expansions a u) ne))

theorem Packed.keep {t : D} (h : Packed w a s) (num : t.regs 17 = s.regs 17)
    (ptr : t.regs 18 = s.regs 18) (keep : ∀ j, j < B → t.mem j = s.mem j) :
    Packed w a t := by
  have enough := pairs_extent a
  refine ⟨?_,num.trans h.tests,ptr.trans h.ptr,h.table.keep (fun j hj => keep j (by omega))⟩
  obtain ⟨p,ret,fit,room,cells,valid⟩ := h.coords
  have eq := Sum.inl.inj (ret.symm.trans h.ptr)
  subst p
  refine ⟨_,ptr.trans ret,fit,room,Record.keepSlice cells ?_,valid⟩
  intro j _ hj
  change j < P+((indexEnc.encode (MatrixAlgorithms.indices (ids (pairs a)))) ++
    indexEnc.encode (MatrixAlgorithms.indices (keys (pairs a)))).length at hj
  rw [List.length_append,index_length,index_length] at hj
  exact keep j (by omega)

theorem selectTest_spec (h : Packed w a s) (data : Holds s v u)
    (safe : ceiling a.n a.m a.k ≤ v) (top : v+a.m < 2^w) (dim : a.n < 2^w)
    (small : a.q ≤ a.k*a.n) (pos : ∀ i, 0 < balances a.n (sizes a.labels) i) (ne : 0 < a.q) :
    ∃ t, ExecWithin w (selectTest a.n a.m a.k v) s t (budget a.n a.m a.k) ∧
      Packed w a t ∧ Selected a u t ∧ real.validMove w (t.regs 8) = true ∧
      ∀ j, ceiling a.n a.m a.k ≤ j → t.mem j = s.mem j := by
  have bound := pairs_bound a
  rw [mul_add,mul_one,← mul_assoc,mul_comm a.m 2,mul_assoc] at bound
  have enough := pairs_extent a
  unfold ceiling at safe
  obtain ⟨t,run,idx,val,keep⟩ := opening_spec h data enough (by omega) top dim (by omega) pos ne
  have cost : openingTime a.n a.m a.k a.q Z + 1 ≤ budget a.n a.m a.k := by
    unfold budget openingTime
    rw [mul_add a.m a.k 1,mul_one]
    omega
  have full := run.seq (exec_realCopy (b := 19) val)
  refine ⟨_,full.within.mono cost,h.keep (Frame.saved full.within 17 (by rfl))
    (Frame.saved full.within 18 (by rfl)) (fun j hj => keep j (.inl hj)),⟨ne,idx,rfl⟩,?_,
    fun j hj => keep j (by unfold ceiling at hj; omega)⟩
  · change real.validMove w (t.regs 8) = true
    rw [idx]
    exact decide_eq_true ((Order.firstMin (expansions a u) ne).isLt.trans (by omega))

end UniformCut.SparseTests.Owners

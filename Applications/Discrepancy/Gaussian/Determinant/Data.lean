import Applications.Discrepancy.Gaussian.Determinant.Quotient

/-! The two components occupy separate row-major arrays. A second
pair receives the next minor and becomes the source on the next pass.
Memory outside the caller's interval and registers 32–47 are preserved. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM
open Matrix MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q r u b i j k lo hi : ℕ} {s a t : X}
    {x y z : G} {A : Table n} {B : Table (n+1)} {c : Fin (n+1)}

structure Stored (s : X) (w p q : ℕ) (A : Table n) : Prop where
  re : ArrayAt s w p (flat (A.map Prod.fst))
  im : ArrayAt s w q (flat (A.map Prod.snd))

theorem Stored.keep (h : Stored s w p q A) (mem : t.mem = s.mem) : Stored t w p q A :=
  ⟨h.re.keep mem,h.im.keep mem⟩

structure Space (w lo hi p q r u n : ℕ) : Prop where
  low : lo ≤ p
  high : q+n*n ≤ hi
  ordered : p+n*n ≤ q
  outLow : lo ≤ r
  outHigh : u+n*n ≤ hi
  outOrder : r+n*n ≤ u
  disjoint : q+n*n ≤ r ∨ u+n*n ≤ p
  fit : hi < 2^w
  one : 1 < 2^w

theorem Space.swap (h : Space w lo hi p q r u (n+1)) : Space w lo hi r u p q n := by
  obtain ⟨a,b,c,d,e,f,g,i,j⟩ := h
  have : n*n ≤ (n+1)*(n+1) := Nat.mul_le_mul (Nat.le_succ n) (Nat.le_succ n)
  exact ⟨d,by omega,by omega,a,by omega,by omega,by omega,i,j⟩

theorem Space.square (h : Space w lo hi p q r u n) : n*n < 2^w :=
  (Nat.le_add_left ..).trans_lt (h.high.trans_lt h.fit)

theorem Space.dim (h : Space w lo hi p q r u n) : n < 2^w := by
  exact (Nat.le_mul_self n).trans_lt h.square

structure Args (s : X) (p q r u n : ℕ) : Prop where
  zero : s.regs 0 = .inl 0
  one : s.regs 1 = .inl 1
  dim : s.regs 2 = .inl n
  re : s.regs 4 = .inl p
  im : s.regs 5 = .inl q
  dstRe : s.regs 6 = .inl r
  dstIm : s.regs 7 = .inl u

def Stable (s t : X) := ∀ i : Fin 48, i < 3 ∨ 4 ≤ i ∧ i ≤ 7 ∨ 26 ≤ i → t.regs i = s.regs i

theorem Args.keep (h : Args s p q r u n) (f : Stable s t) : Args t p q r u n :=
  ⟨(f 0 (by decide)).trans h.zero,(f 1 (by decide)).trans h.one,
    (f 2 (by decide)).trans h.dim,(f 4 (by decide)).trans h.re,
    (f 5 (by decide)).trans h.im,(f 6 (by decide)).trans h.dstRe,(f 7 (by decide)).trans h.dstIm⟩

def Preserved (s t : X) (lo hi : ℕ) :=
  Frame {i : Fin 48 | i < 32} {j : ℕ | lo ≤ j ∧ j < hi} s t

end
end MatrixDiscrepancy.Gaussian.Exact.RAM

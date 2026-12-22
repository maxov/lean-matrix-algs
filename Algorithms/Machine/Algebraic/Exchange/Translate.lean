module
public import Algorithms.Machine.Algebraic.Exchange.Address

/-! Each access takes at most three comparisons and one shift. -/
@[expose] public section
namespace RAMLib.Algebraic.Exchange
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
local notation "M" => model K less
variable {w r p q k j n : ℕ} {x y : Data (model K less) r} {s t : Data (model K less) (r+1)}
variable {a : Fin r}

local notation "tmp" => Fin.last r

theorem Holds.translate (h : Holds p q k x s) (sep : p+k ≤ q) (room : q+k < 2^w)
    (ptr : x.regs a = .inl j) (fit : j < 2^w) :
    Computes w p q k x s (Exchange.translate p q k a) (atIndex p q k j) 11 := by
  have lim : q-p < 2^w := by omega
  apply h.check (n := 8) ptr fit (by omega)
  · intro lt u hu
    rw [atIndex,ite_eq_left lt]
    apply hu.check (n := 5) ptr fit (by omega)
    · intro lo v hv
      rw [ite_eq_left lo]
      exact hv.copy ptr fit (by decide)
    intro lo v hv
    rw [ite_eq_right (not_lt.mpr lo)]
    apply hv.check (n := 2) ptr fit (by omega)
    · intro hi z hz
      rw [ite_eq_left hi]
      have mid := hz.tmp (.inl (q-p))
      have add := exec_wordAdd (dst := tmp) (b := tmp) (v := q-p)
        ((mid.regs a).trans ptr) (by simp [Data.set]) (by omega : j+(q-p) < 2^w)
      exact ⟨_,⟨2,le_rfl,(exec_word lim).seq add⟩,mid.tmp _,by simp [Data.set]⟩
    intro hi z hz
    rw [ite_eq_right (not_lt.mpr hi)]
    exact hz.copy ptr fit (by decide)
  intro ge u hu
  rw [atIndex,ite_eq_right (not_lt.mpr ge)]
  apply hu.check (n := 5) ptr fit room
  · intro hi v hv
    rw [ite_eq_left hi]
    have mid := hv.tmp (.inl (q-p))
    have sub := exec_wordSub (dst := tmp) (b := tmp) (j := q-p)
      ((mid.regs a).trans ptr) (by simp [Data.set]) fit (by omega)
    exact ⟨_,⟨2,by decide,(exec_word lim).seq sub⟩,mid.tmp _,by simp [Data.set]⟩
  intro hi v hv
  rw [ite_eq_right (not_lt.mpr hi)]
  exact hv.copy ptr fit (by decide)

end RAMLib.Algebraic.Exchange

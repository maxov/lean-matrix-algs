import Applications.Discrepancy.Gaussian.Inverse.Select

/-! Materialize all four blocks above the two input arrays. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Double
open Matrix MatrixAlgorithms.Dense
open MatrixDiscrepancy.RationalProjector.RowSelect.RAM (High invertGram invert_spec)
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n w p q b r : ℕ} {s a t : X} {A : Table n} {x : G}

def square (n : ℕ) := (n+n)*(n+n)
def dest (n : ℕ) := work n+square n
def limit (n : ℕ) := dest n+MatrixAlgorithms.Elimination.scratch (n+n)

structure Header (s : X) (n : ℕ) : Prop where
  dim : s.regs 24 = .inl n
  one : s.regs 25 = .inl 1
  re : s.regs 26 = .inl 2
  im : s.regs 27 = .inl (imag n)
  len : s.regs 28 = .inl (n*n)
  total : s.regs 29 = .inl (square n)
  zero : s.regs 30 = .inl 0
  stride : s.regs 31 = .inl (n+n)
  src : s.regs 35 = .inl (work n)
  dst : s.regs 36 = .inl (dest n)
  lower : s.regs 37 = .inl (dest n+(n+n)*n)

theorem Header.keep (h : Header s n) (f : High s t) : Header t n :=
  ⟨(f 24 (by decide)).trans h.dim,(f 25 (by decide)).trans h.one,(f 26 (by decide)).trans h.re,
    (f 27 (by decide)).trans h.im,(f 28 (by decide)).trans h.len,(f 29 (by decide)).trans h.total,
    (f 30 (by decide)).trans h.zero,(f 31 (by decide)).trans h.stride,
    (f 35 (by decide)).trans h.src,(f 36 (by decide)).trans h.dst,(f 37 (by decide)).trans h.lower⟩

def slots : Tabulate 48 := ⟨3,29,25,35,8,17,by decide,by decide⟩
def fill : Prog := slots.program entry
def fillTime (n : ℕ) := 1+(square n*(18+3+2)+2)

theorem fill_spec (h : Header s n) (mat : Stored s w 2 (imag n) A) (fit : dest n < 2^w) :
    ∃ t, Exec w fill s t (fillTime n) ∧ Header t n ∧
      ArrayAt t w (work n) (flat (doubled A)) ∧ UnchangedOutside s t (work n) (square n) := by
  have size := (Nat.le_add_left (square n) (work n)).trans_lt fit
  obtain ⟨t,run,_,data,f,rest⟩ := slots.spec (fun i => 24 ≤ i) (b := 18) (element := entry)
    (z := fun i => .inr (flat (doubled A) i))
    (fun i hi => by change i ≠ 3 ∧ i ≠ 17; omega) (by decide)
    (fun _ => rfl) h.one h.total h.src size fit.le rfl (by
      intro j d g
      have fr : UnchangedOutside s d (work n) j.val := g.rest
      have mat' : Stored d w 2 (imag n) A :=
        ⟨fr.array mat.re (Or.inl (by unfold work imag; omega)),fr.array mat.im (Or.inl le_rfl)⟩
      have hd := h.keep g.keep
      obtain ⟨u,go,out,f⟩ := entry_spec j g.idx hd.dim hd.stride hd.re hd.im mat' size
      exact ⟨_,go,out,(f.reg 3 (by decide)).trans g.idx,
        fun i hi => f.reg i (by simp; omega),f.mem_eq⟩)
  exact ⟨_,run,h.keep f,⟨fit,data⟩,rest⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Double

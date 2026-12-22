import Algorithms.Matrix.Indexed.Kernel

/-! Sum values with equal keys and return each group total at every
member of the group. The accumulation buffer needs no initialization. -/
noncomputable section
namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {m n w p q r a : ℕ} {s : D} {index : Fin m → Fin n} {values : Vec m}

def groupSum : Block :=
  .seq (.op (.copy 13 4)) <| .seq scatterFresh <| .seq (.op (.copy 5 4)) <|
  .seq (.op (.copy 4 18)) gather

theorem groupSum_spec (head : Bounds s m) (keys : s.regs 7 = .inl q)
    (src : s.regs 6 = .inl r) (dst : s.regs 18 = .inl p) (tmp : s.regs 4 = .inl a)
    (size : s.regs 14 = .inl n) (room : a+n < 2^w)
    (low : q+m ≤ p) (high : p+m ≤ a) (fit : r+m ≤ a)
    (xs : Indices s q index) (ys : Holds s r values) :
    ∃ t, Exec w groupSum s t (20*m+4*n+13) ∧
      Holds t p (scattered index values 0 ∘ index) ∧
      (∀ j, j < p ∨ p+m ≤ j → j < a ∨ a+n ≤ j → t.mem j = s.mem j) := by
  have start := exec_copy (dst := 13) tmp (by omega : a < 2^w)
  let d := s.set 13 (.inl a)
  obtain ⟨u,run,sums,fr⟩ := scatterFresh_spec (s := d) (p := a) (v := values) (index := index)
    ⟨head.one,head.len⟩ tmp rfl size src keys room (by omega) (by omega)
    (.inl fit) (.inl (by omega)) ys xs
  have mem (j) (h : j < a ∨ a+n ≤ j) : u.mem j = s.mem j := fr.mem j (by simp; omega)
  have table := exec_copy (dst := 5) ((fr.reg 4 (by decide)).trans tmp) (by omega : a < 2^w)
  let v := u.set 5 (.inl a)
  have base := exec_copy (s := v) (a := 18) (dst := 4) (n := p)
    ((fr.reg 18 (by decide)).trans dst) (by omega : p < 2^w)
  let z := v.set 4 (.inl p)
  obtain ⟨t,read,_,out,_,keep⟩ := gather_spec (s := z) (index := index)
    (p := p) (q := a) (x := scattered index values 0)
    ⟨(fr.reg 1 (by decide)).trans head.one,(fr.reg 2 (by decide)).trans head.len⟩
    rfl rfl ((fr.reg 7 (by decide)).trans keys) (by omega : m < 2^w)
    (by omega) room.le (by omega) (.inr high) (.inl low)
    sums (fun i => (mem _ (by omega)).trans (xs i))
  refine ⟨t,?_,out,fun j h k => (keep j h).trans (mem j k)⟩
  rw [show 20*m+4*n+13 = 1+(4*n+m*11+7+(1+(1+(1+(m*9+2))))) by omega]
  exact start.seq (run.seq (table.seq (base.seq read)))

end MatrixAlgorithms.Kernel

import Applications.Discrepancy.Gaussian.Dyadic.Trace

/-! Recover the exact numerator and denominator bound from the
trace, using field registers even when neither integer fits in a word. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Dyadic
open MatrixDiscrepancy.Scale Translate
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q i j k H : ℕ} {s a t : X} {A : Table n} {x : ℚ}

def slots : Fin 7 ↪ Fin 48 := Fin.castLEEmb (by decide)
def magnitude (n : ℕ) (x : ℚ) := max x.num.natAbs (n*x.den)

def measure : Prog :=
  .seq (.op (.copy 0 9)) <| .seq (Denominator.program slots 7) <|
  .seq (.op (.alu .mul 0 ![9,7])) <| .seq (.op (.alu .mul 8 ![10,7])) <|
  .seq (Denominator.magnitude slots) (takeMax 0 8)

theorem measure_spec (w : ℕ) (trace : s.regs 9 = .inr x) (dim : s.regs 10 = .inr (n:ℚ)) :
    ∃ t, ExecWithin w measure s t (1+(Denominator.cost x+(1+(1+(3+2))))) ∧
      t.regs 0 = .inr (magnitude n x : ℚ) := by
  let a := s.set 0 (.inr x)
  obtain ⟨b,den,out⟩ := Denominator.program_spec (u := slots) (acc := 7)
    (s := a) (x := x) w rfl (by decide)
  have f := Frame.scratch den {i : Fin 48 | i < 8} (by decide)
  have num := exec_mul (w := w) (dst := 0) (x := x) ((f.reg 9 (by decide)).trans trace) out
  let c := b.set 0 (.inr (x*x.den))
  have scale := exec_mul (w := w) (s := c) (dst := 8) (a := 10) (b := 7)
    (x := (n:ℚ)) (y := (x.den:ℚ)) (by exact (f.reg 10 (by decide)).trans dim) out
  let d := c.set 8 (.inr ((n:ℚ)*x.den))
  obtain ⟨u,run,value⟩ := Denominator.magnitude_spec (u := slots) (s := d)
    (x := x*x.den) w rfl
  have g := Frame.scratch run.within {0,2} (by decide)
  obtain ⟨t,last,v,_⟩ := takeMax_spec (a := 0) (b := 8) (y := (n:ℚ)*x.den)
    w value ((g.reg 8 (by decide)).trans rfl)
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg x.den : (0:ℚ) ≤ x.den),Denominator.num_eq] at v
  refine ⟨_,(move trace).within.seq (den.seq (num.seq (scale.seq (run.seq last))).within),?_⟩
  rw [v,magnitude,Nat.cast_max,Nat.cast_mul]

theorem limit_le (A : Table n) :
    Nat.clog 2 (Denominator.limit (realTrace A)) ≤ searchHeight A := by
  cases n with
  | zero => simp [searchHeight,height,realTrace,Denominator.limit]
  | succ n =>
    apply Nat.clog_mono_right
    apply max_le_max
    · apply Nat.ceil_le.mpr
      rw [← Denominator.num_eq]
      exact le_mul_of_one_le_right (abs_nonneg _) (by exact_mod_cast (realTrace A).den_pos)
    · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos n)

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Dyadic

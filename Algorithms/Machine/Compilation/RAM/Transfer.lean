import Algorithms.Machine.Compilation.RAM.Simulation

/-! A finite binary machine on any supplied initial cursor. The same
run certifies the final rational store and the result on its real
image. Arbitrary programs can diverge, so the premise is a successful
execution of the original Frontier program. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

open Cell

variable {r n w : ℕ}

variable {p : Program M r} {s t : State M r} {v : ℕ ⊕ ℚ}

theorem Priced.computes {code d e cost} (h : Priced code d e cost)
    {N : ℕ} (input : d.length ≤ N) :
    let T := 2*cost + 4*N + 4
    (compile code).ComputesInTimeAndSpace d e T (3*(T+1)) := by
  obtain ⟨l,k,_,run,le,paid⟩ := h
  apply run.computes
  unfold io
  omega

theorem Priced.growth_bound {code d e cost} (h : Priced code d e cost) :
    ∃ l k, Run code d e l ∧ Wire.Executes code d e k ∧
      k ≤ cost ∧ k ≤ l.length * (6*l.sum+2) ∧ k+e.length+1 ≤ (d.length+1)*10^l.length := by
  obtain ⟨l,k,log,run,le,paid⟩ := h
  have := growth log
  exact ⟨l,k,log,run,by omega,le.trans (bound l l.sum
    (fun _ hj => List.single_le_sum (fun x _ => Nat.zero_le x) _ hj)),by omega⟩

open RAMLib.Algebraic.Rational in
theorem transfer (p : Program real r) (c : Cursor)
    (run : Runs w (p.map lower) (RAM.state c) t n)
    (halt : step w (p.map lower) t = .halt v) :
    ∃ z, decode z.2 = t.data ∧ val (result z) = v ∧
      Runs w p (Rational.state (RAM.state c)) (Rational.state t) n ∧
      step w p (Rational.state t) = .halt (Rational.value v) ∧
      Priced (program (p.map lower) (Proc.self Cursor) (Proc.self Cursor))
        (encode c) (encode z) (budget (p.map lower) (Proc.self Cursor) (Proc.self Cursor)
          (n+1) (encode c).length) := by
  obtain ⟨z,data,out,h⟩ := priced (Proc.self Cursor) (Proc.self Cursor) c run halt le_rfl le_rfl
  exact ⟨z,data,out,Rational.runs run,Rational.halt.mpr halt,h⟩

end
end BitComplexity.Wire.RAM

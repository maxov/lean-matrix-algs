import Algorithms.Machine.Compilation.Compiler.Time
import Algorithms.Machine.Compilation.Arithmetic

namespace BitComplexity.Wire

/-- H counts executed stack instructions, including unary loops.
Even without a bound on intermediate widths, one operation can at
most double the data stack (or push a single bit). -/
theorem growth {p d e l} (h : Run p d e l) :
    ticks l + e.length + 1 ≤ (d.length+1) * 10^l.length := by
  have combine {d e f : Word} {l r : Log}
      (a : ticks l + e.length + 1 ≤ (d.length+1)*10^l.length)
      (b : ticks r + f.length + 1 ≤ (e.length+1)*10^r.length) :
      ticks (l++r) + f.length + 1 ≤ (d.length+1)*10^(l++r).length := by
    rw [List.length_append,pow_add,← mul_assoc]
    have m := Nat.mul_le_mul_right (10^r.length) a
    have c := Nat.le_mul_of_pos_right (ticks l) (show 0 < 10^r.length by exact pow_pos (by decide) _)
    rw [show ticks l + e.length + 1 = ticks l + (e.length+1) by omega,add_mul] at m
    rw [show ticks (l++r) = ticks l + ticks r by simp [ticks]]
    omega
  induction h with
  | seq _ _ a b => exact combine a b
  | branch _ a =>
    simp [ticks,pow_succ,← mul_assoc,add_mul] at *
    omega
  | loop _ _ a b =>
    have := combine a b
    rw [List.cons_append,List.length_cons,List.length_cons,pow_succ,← mul_assoc]
    simp only [ticks,List.map_cons,List.sum_cons,add_mul] at *
    omega
  | push | stop | drop | dup | swap => simp [ticks]; omega
  | _ => simp [ticks]

variable {X Y : Type} [Format X] [Format Y]
/-- A concrete execution and its full scan log. Encoded input and
output are the machine interface. No auxiliary tapes need initialization. -/
structure Certificate (p : Op) (d e : Word) (l : Log) (k : ℕ) : Prop where
  run : Run p d e l
  machine : Executes p d e k
  measured : k ≤ ticks l
  paid : ∀ n, d.length ≤ n → ticks l + e.length ≤ limit p n

theorem certify {f : X → Y} (a : Proc f) (x : X) :
    ∃ l k, Certificate a.code (encode x) (encode (f x)) l k := by
  obtain ⟨l,h⟩ := a.runs x []
  simp only [List.append_nil] at h
  obtain ⟨k,b,t⟩ := execute h.run
  exact ⟨l,k,h.run,t,b,fun n g => by have := h.cost 0 n (by omega); omega⟩

theorem Certificate.static {p d e l k} (c : Certificate p d e l k) (n : ℕ)
    (le : d.length ≤ n) : ticks l ≤ limit p n :=
  (Nat.le_add_right _ _).trans (c.paid n le)

def total (p : Op) (n : ℕ) := 2*limit p n + 4*n + 4

theorem Certificate.computes {p d e l k} (c : Certificate p d e l k)
    (n : ℕ) (le : d.length ≤ n) :
    (compile p).ComputesInTimeAndSpace d e (total p n) (3*(total p n+1)) := by
  apply c.machine.computes
  have := c.measured
  have := c.paid n le
  unfold io total
  omega

theorem Proc.computes {f : X → Y} (p : Proc f) (x : X) :
    let n := total p.code (encode x).length
    (compile p.code).ComputesInTimeAndSpace (encode x) (encode (f x)) n (3*(n+1)) := by
  obtain ⟨_,_,c⟩ := certify p x
  exact c.computes _ le_rfl

end BitComplexity.Wire

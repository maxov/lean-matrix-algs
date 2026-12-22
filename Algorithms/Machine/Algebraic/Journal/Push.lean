module
public import Algorithms.Machine.Algebraic.Journal.Code

/-! Record a protected store, then execute it through the ordinary
compiler. The old log and all other protected cells stay intact. -/
@[expose] public section
namespace RAMLib.Algebraic.Journal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} {w lo hi base n : ℕ} {initial mem other : ℕ → ℕ ⊕ K}
variable [Field K] [DecidableEq K] {less : K → K → Option Bool}
local notation "M" => model K less
variable {s t : Data (model K less) 10}
variable {r v p k cap fuel : ℕ} {x y : Data (model K less) r}
local notation "start" => p+r
local notation "stop" => p+r+2^w

theorem Holds.push (h : Holds w v p k cap initial (fuel+1) x s) {j : ℕ} {a i : Fin r}
    (idx : s.regs 3 = .inl j) (small : j < k) (ok : admissible w (x.regs i) = true)
    (run : (Op.store a i).eval w x = some (x.write j (x.regs i))) :
    ∃ t u, Exec v append s t 6 ∧
      ExecWithin v (Registers.rename low (Spill.step (.store a i))) t u 10 ∧
      Holds w v p k cap initial fuel (x.write j (x.regs i)) u := by
  obtain ⟨n,ptr,budget,fit,log,keep⟩ := h.2.history
  have sz := h.2.size
  have valid := h.2.valid (start+j) (by omega) (by omega)
  obtain ⟨t,record,cursor,regs,addr,val,fr⟩ := append_spec ptr h.2.one
    (lo := start) h.1.memory idx valid (by omega) (by omega)
  have hs : Spill.Holds w v p t.mem x (Registers.view low t) :=
    ⟨h.1.room,(regs 0 (by decide)).trans h.1.regs,(regs 1 (by decide)).trans h.1.memory,
      fun i => (fr _ (by have := i.isLt; omega)).trans (h.1.slots i),
      fun i hi => (fr (start+i) (.inl ((Nat.add_lt_add_left hi _).trans_le
        (Nat.le_add_right ..)))).trans (h.1.data i hi),fun _ _ => rfl⟩
  obtain ⟨_,e,next⟩ := hs.instruction run
  obtain ⟨u,go,out,reg⟩ := Registers.invokeWithin (by decide : 6 ≤ 10) e
  rw [← out] at next
  have same (l) (hl : l < k) (ne : l ≠ j) : u.mem (start+l) = s.mem (start+l) := by
    have lt : l < 2^w := by omega
    have eq := next.data l lt
    simp only [Data.write,Function.update_of_ne ne] at eq
    exact eq.trans (h.1.data l lt).symm
  have safe (l) (hl : l < p ∨ stop ≤ l) (avoid : l < stop+2*n ∨ stop+2*n+2 ≤ l) :
      u.mem l = s.mem l := (next.keep l hl).trans (fr l avoid)
  refine ⟨t,u,record,go,{next with keep := fun _ _ => rfl},
    (reg 7 (by decide)).trans ((regs 7 (by decide)).trans h.2.one),
    (reg 8 (by decide)).trans ((regs 8 (by decide)).trans h.2.logBase),
    (reg 9 (by decide)).trans ((regs 9 (by decide)).trans h.2.count),sz,?_,n+1,?_,
    by omega,fit,log.push (by omega) (by omega) valid
      ((next.keep _ (by omega)).trans addr) ((next.keep _ (by omega)).trans val) ?_,
    fun l hl => (safe l (by omega) (by omega)).trans (keep l (by omega))⟩
  · intro l le lt
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    by_cases eq : d = j
    · subst d
      have data := next.data j (small.trans_le (Nat.le_of_add_le_add_left sz))
      change u.mem _ = _ at data
      simp only [data,Data.write,Function.update_self]
      exact wider h.1.wide ok
    rw [same d (by omega) eq]
    exact h.2.valid _ le lt
  · rw [reg 6 (by decide),cursor,Nat.mul_succ,← Nat.add_assoc]
  intro l hl
  rcases hl with ⟨le,lt,ne⟩|hi
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    exact same d (by omega) (by omega)
  exact safe l (by omega) (by omega)

end RAMLib.Algebraic.Journal

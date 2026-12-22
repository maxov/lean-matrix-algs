module

public import Algorithms.Machine.Algebraic.Array
public import Algorithms.Machine.Algebraic.Arithmetic
public import Algorithms.Machine.Algebraic.Scan

/-! A counted, in-place array update over an algebraic RAM. Each iteration
may read all cells from the current one onwards in their original state.
The caller selects registers and an element block that produces one cell. -/
@[expose] public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

structure Tabulate (r : ℕ) where
  idx : Fin r
  len : Fin r
  one : Fin r
  dst : Fin r
  val : Fin r
  tmp : Fin r
  separate : idx ≠ tmp
  safe : val ≠ tmp

namespace Tabulate
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
  {r n p w b : ℕ} {s : Data (model K less) r} {z : Fin n → ℕ ⊕ K}

def program (u : Tabulate r) (element : Code (model K less) r) : Code (model K less) r :=
  .seq (.op (.const u.idx (.word 0))) <|
  .loop (belowLength u.idx u.len) <|
  .seq element (.seq (storeAt u.val u.tmp u.dst u.idx) (.op (.alu .wordAdd u.idx ![u.idx,u.one])))

structure Prefix (u : Tabulate r) (P : Fin r → Prop) (s : Data (model K less) r)
    (p : ℕ) (z : Fin n → ℕ ⊕ K) (i : ℕ) (d : Data (model K less) r) : Prop where
  keep : ∀ j, P j → d.regs j = s.regs j
  idx : d.regs u.idx = .inl i
  written : ∀ j : Fin n, j.val < i → d.mem (p+j.val) = z j
  rest : ∀ a, a < p ∨ p+i ≤ a → d.mem a = s.mem a

theorem spec (u : Tabulate r) (P : Fin r → Prop) {element : Code (model K less) r}
    (spare : ∀ j, P j → j ≠ u.idx ∧ j ≠ u.tmp)
    (fixed : P u.one ∧ P u.len ∧ P u.dst)
    (valid : ∀ j, admissible w (z j) = true)
    (one : s.regs u.one = .inl 1) (len : s.regs u.len = .inl n) (base : s.regs u.dst = .inl p)
    (fit : n < 2 ^ w) (room : p + n ≤ 2 ^ w)
    (pure : readOnly element) (eval : ∀ (j : Fin n) d, u.Prefix P s p z j.val d →
      ∃ e, Exec w element d e b ∧ e.regs u.val = z j ∧ e.regs u.idx = .inl j.val ∧
        (∀ i, P i → e.regs i = d.regs i) ∧ e.mem = d.mem) :
    ∃ t, Exec w (u.program element) s t (1 + (n * (b + 3 + 2) + 2)) ∧
      WritesIn w (u.program element) s (Set.Ico p (p+n)) ∧ (∀ j : Fin n, t.mem (p+j.val) = z j) ∧
      (∀ i, P i → t.regs i = s.regs i) ∧ (∀ a, a < p ∨ p+n ≤ a → t.mem a = s.mem a) := by
  have start : u.Prefix P s p z 0 (s.set u.idx (.inl 0)) := by
    refine ⟨fun j hj => Function.update_of_ne (spare j hj).1 _ _, by simp [Data.set], ?_, fun _ _ => rfl⟩
    exact fun _ h => False.elim (Nat.not_lt_zero _ h)
  let step : Code (model K less) r :=
    .seq element (.seq (storeAt u.val u.tmp u.dst u.idx) (.op (.alu .wordAdd u.idx ![u.idx,u.one])))
  have next (i : ℕ) (d : Data (model K less) r) (h : u.Prefix P s p z i d) (hi : i < n) :
      ∃ t, Exec w step d t (b + 3) ∧ WritesIn w step d (Set.Ico p (p+n)) ∧
        u.Prefix P s p z (i+1) t := by
    let j : Fin n := ⟨i, hi⟩
    obtain ⟨e, run, val, idx, keep, mem⟩ := eval j d h
    have k (l) (hl : P l) := (keep l hl).trans (h.keep l hl)
    have hp := (k _ fixed.2.2).trans base
    have incVal := (k _ fixed.1).trans one
    have store := exec_storeAt (src := u.val) (tmp := u.tmp) hp idx (by change p+i < 2^w; omega)
      u.safe (by rw [val]; exact valid j)
    rw [val] at store
    let a := (e.set u.tmp (.inl (p+i))).write (p+i) (z j)
    have inc := exec_wordAdd (x := a) (dst := u.idx) (a := u.idx) (b := u.one) (u := i) (v := 1)
      (by simpa [a,Data.write,Data.set,u.separate] using idx)
      (by simpa [a,Data.write,Data.set,(spare _ fixed.1).2] using incVal) (by omega : i+1 < 2^w)
    refine ⟨_, run.seq (store.seq inc), ?_, ?_, ?_, ?_, ?_⟩
    · exact AtOps.seq run.within (WritesIn.read pure)
        (AtOps.seq store.within (writesAt hp idx (by change p+i < 2^w; omega)
          (by simp [j,hi])) (WritesIn.read rfl))
    · intro l hl
      obtain ⟨hidx, htmp⟩ := spare l hl
      simp [a,Data.set,Data.write,hidx,htmp,k l hl]
    · simp [Data.set]
    · intro l hl
      by_cases eq : l = j
      · subst l
        simp [a,Data.set,Data.write,j]
      have ne : l.val ≠ i := fun e => eq (Fin.ext e)
      simp [a,Data.set,Data.write,Function.update_of_ne (by omega : p+l.val ≠ p+i),
        mem,h.written l (by omega)]
    · intro v hv
      simp [a,Data.set,Data.write,Function.update_of_ne (by omega : v ≠ p+i),mem,h.rest v (by omega)]
  have bounds (i : ℕ) (d : Data (model K less) r) (h : u.Prefix P s p z i d) :=
    And.intro h.idx ((h.keep _ fixed.2.1).trans len)
  obtain ⟨t, loop, done⟩ := scanExact (body := step) (b := b+3) u.idx u.len fit (u.Prefix P s p z)
    bounds start (fun i d h hi => let ⟨t,r,_,inv⟩ := next i d h hi; ⟨t,r,inv⟩)
  have writes := writesScan (body := step) (b := b+3) (W := Set.Ico p (p+n)) u.idx u.len fit
    (u.Prefix P s p z) bounds start (fun i d h hi =>
      let ⟨t,r,h',inv⟩ := next i d h hi; ⟨t,r.within,h',inv⟩)
  have init := exec_word (s := s) (dst := u.idx) (Nat.two_pow_pos w)
  exact ⟨t,init.seq loop,AtOps.seq init.within (WritesIn.read rfl) writes,
    fun j => done.written j j.isLt,done.keep,done.rest⟩

end Tabulate
end RAMLib.Algebraic

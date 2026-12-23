module
public import Algorithms.Machine.Algebraic.Tabulate

/-! Map a variable-cost scalar block over a field array. The first output
replaces the input, and the second goes to a disjoint array. -/
@[expose] public section
namespace RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic

structure MapPair (r : ℕ) extends Tabulate r where
  other : Fin r
  arg : Fin r
  distinct : arg ≠ tmp
  live : idx ≠ arg

namespace MapPair
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
  {r n p q w b : ℕ} {s : Data (model K less) r} {x y z : Fin n → K}

def step (u : MapPair r) (f : Code (model K less) r) : Code (model K less) r :=
  .seq (loadAt u.arg u.tmp u.dst u.idx) <| .seq f <|
  .seq (storeAt u.val u.tmp u.dst u.idx) <|
  .seq (storeAt u.arg u.tmp u.other u.idx) (.op (.alu .wordAdd u.idx ![u.idx,u.one]))

def program (u : MapPair r) (f : Code (model K less) r) : Code (model K less) r :=
  .seq (.op (.const u.idx (.word 0))) (.loop (belowLength u.idx u.len) (u.step f))

private structure Inv (u : MapPair r) (P : Fin r → Prop) (s : Data (model K less) r)
    (p q : ℕ) (y z : Fin n → K) (i : ℕ) (d : Data (model K less) r) : Prop where
  keep : ∀ j, P j → d.regs j = s.regs j
  idx : d.regs u.idx = .inl i
  first : ∀ j : Fin n, j.val < i → d.mem (p+j.val) = .inr (y j)
  second : ∀ j : Fin n, j.val < i → d.mem (q+j.val) = .inr (z j)
  rest : ∀ a, (a < p ∨ p+i ≤ a) → (a < q ∨ q+i ≤ a) → d.mem a = s.mem a

/-- The scalar routine receives the current entry in arg and returns
the new entry in val and the auxiliary result in arg. It may use
parameters from any of the preserved registers. -/
theorem spec (u : MapPair r) (P : Fin r → Prop) {f : Code (model K less) r}
    (spare : ∀ j, P j → j ≠ u.idx ∧ j ≠ u.tmp ∧ j ≠ u.arg)
    (fixed : P u.one ∧ P u.len ∧ P u.dst ∧ P u.other)
    (one : s.regs u.one = .inl 1) (len : s.regs u.len = .inl n)
    (base : s.regs u.dst = .inl p) (aux : s.regs u.other = .inl q)
    (fit : n < 2 ^ w) (room : p+n ≤ 2^w) (space : q+n ≤ 2^w)
    (apart : p+n ≤ q ∨ q+n ≤ p) (input : ∀ j : Fin n, s.mem (p+j.val) = .inr (x j))
    (eval : ∀ (j : Fin n) (d : Data (model K less) r), d.regs u.arg = .inr (x j) →
      (∀ l, P l → d.regs l = s.regs l) →
      ∃ e, ExecWithin w f d e b ∧ e.regs u.val = .inr (y j) ∧ e.regs u.arg = .inr (z j) ∧
        (∀ l, P l ∨ l = u.idx → e.regs l = d.regs l) ∧ e.mem = d.mem) :
    ∃ t, ExecWithin w (u.program f) s t (1 + (n * (2+(b+(2+(2+1)))+2) + 2)) ∧
      (∀ j : Fin n, t.mem (p+j.val) = .inr (y j)) ∧
      (∀ j : Fin n, t.mem (q+j.val) = .inr (z j)) ∧
      (∀ l, P l → t.regs l = s.regs l) ∧
      ∀ a, (a < p ∨ p+n ≤ a) → (a < q ∨ q+n ≤ a) → t.mem a = s.mem a := by
  have start : u.Inv P s p q y z 0 (s.set u.idx (.inl 0)) :=
    ⟨fun j hj => Function.update_of_ne (spare j hj).1 _ _, by simp [Data.set],
      fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ _ _ => rfl⟩
  have next (i d) (h : u.Inv P s p q y z i d) (hi : i < n) :
      ∃ t, ExecWithin w (u.step f) d t (2+(b+(2+(2+1)))) ∧ u.Inv P s p q y z (i+1) t := by
    let j : Fin n := ⟨i,hi⟩
    have load := exec_loadFieldAt (dst := u.arg) (tmp := u.tmp)
      ((h.keep _ fixed.2.2.1).trans base) h.idx (by omega : p+i < 2^w)
      ((h.rest (p+i) (by omega) (by omega)).trans (input j))
    let a := (d.set u.tmp (.inl (p+i))).set u.arg (.inr (x j))
    have saved (l) (hl : P l) : a.regs l = s.regs l := by
      obtain ⟨_,ht,ha⟩ := spare l hl
      simp [a,Data.set,ht,ha,h.keep l hl]
    obtain ⟨e,run,v,zj,keep,mem⟩ := eval j a (by simp [a,Data.set]) saved
    have k (l) (hl : P l) := (keep l (.inl hl)).trans (saved l hl)
    have idx : e.regs u.idx = .inl i := by
      rw [keep _ (.inr rfl)]
      simp [a,Data.set,u.live,u.separate,h.idx]
    have put := exec_storeFieldAt ((k _ fixed.2.2.1).trans base) idx (by omega : p+i < 2^w) u.safe v
    let g := (e.set u.tmp (.inl (p+i))).write (p+i) (.inr (y j))
    have save := exec_storeFieldAt (s := g) (base := u.other) (index := u.idx)
      (by simpa [g,Data.set,Data.write,(spare _ fixed.2.2.2).2.1] using (k _ fixed.2.2.2).trans aux)
      (by simpa [g,Data.set,Data.write,u.separate] using idx)
      (by omega : q+i < 2^w) u.distinct
      (by simpa [g,Data.set,Data.write,u.distinct] using zj : g.regs u.arg = .inr (z j))
    let t := (g.set u.tmp (.inl (q+i))).write (q+i) (.inr (z j))
    have inc := exec_wordAdd (x := t) (dst := u.idx) (a := u.idx) (b := u.one)
      (by simpa [t,g,Data.set,Data.write,u.separate] using idx)
      (by simpa [t,g,Data.set,Data.write,(spare _ fixed.1).2.1] using (k _ fixed.1).trans one)
      (by omega : i+1 < 2^w)
    have rest (l : ℕ) (hp : l ≠ p+i) (hq : l ≠ q+i) : t.mem l = d.mem l := by
      simp [t,g,Data.set,Data.write,Function.update_of_ne hp,Function.update_of_ne hq,mem,a]
    refine ⟨_,load.within.seq (run.seq (put.within.seq (save.within.seq inc.within))),?_,
      by simp [Data.set],?_,?_,?_⟩
    · intro l hl
      obtain ⟨hi,ht,_⟩ := spare l hl
      simp [t,g,Data.set,Data.write,hi,ht,k l hl]
    · intro l hl
      change t.mem _ = _
      by_cases eq : l = j
      · subst l
        simp [t,g,Data.set,Data.write,j,Function.update_of_ne (by omega : p+i ≠ q+i)]
      have ne : l.val ≠ i := fun e => eq (Fin.ext e)
      exact (rest (p+l.val) (by omega) (by omega)).trans (h.first l (by omega))
    · intro l hl
      change t.mem _ = _
      by_cases eq : l = j
      · subst l
        simp [t,Data.write,j]
      have ne : l.val ≠ i := fun e => eq (Fin.ext e)
      exact (rest (q+l.val) (by omega) (by omega)).trans (h.second l (by omega))
    · intro l hp hq
      exact (rest l (by omega) (by omega)).trans (h.rest l (by omega) (by omega))
  obtain ⟨t,loop,h⟩ := scan u.idx u.len fit (u.Inv P s p q y z)
    (fun _ _ h => ⟨h.idx,(h.keep _ fixed.2.1).trans len⟩) start next
  exact ⟨t,(exec_word (s := s) (dst := u.idx) (Nat.two_pow_pos w)).within.seq loop,
    fun j => h.first j j.isLt,fun j => h.second j j.isLt,h.keep,h.rest⟩

end MapPair
end RAMLib.Algebraic

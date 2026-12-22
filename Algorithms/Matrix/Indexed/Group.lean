import Algorithms.Machine.RAM.AccessSet
import Algorithms.Foundations.Sequence.LastMatch
import Algorithms.Matrix.Indexed.Kernel

/-! Two scans for grouping by a computed key. The first scan stores the
last position of each key. The second reads those positions. Only addresses
used by actual keys are written, and no table initialization is required. -/
noncomputable section
namespace MatrixAlgorithms.Kernel
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Sequence
variable {n w p b : ℕ} {s : D} {element : Block} {addr : Fin n → ℕ}

def markLast (element : Block) : Block :=
  .seq (.op (.const 3 (.word 0))) <| .loop (belowLength 3 2) <|
  .seq element (.seq (.op (.store 9 3)) (.op (.alu .wordAdd 3 ![3,1])))

def AddressAt (w : ℕ) (element : Block) (addr : Fin n → ℕ) (b : ℕ) (j : Fin n) (d : D) :=
  ∃ e, Exec w element d e b ∧ e.regs 9 = .inl (addr j) ∧
    e.regs 3 = .inl j.val ∧ Keep d e ∧ e.mem = d.mem

theorem markLast_spec (head : Bounds s n) (fit : n < 2^w) (room : ∀ j, addr j < 2^w)
    (pure : readOnly element) (eval : ∀ (j : Fin n) d, Keep s d →
      (∀ a, a ∉ Set.range addr → d.mem a = s.mem a) →
      d.regs 3 = .inl j.val → AddressAt w element addr b j d) :
    ∃ t, ExecWithin w (markLast element) s t (n*(b+4)+3) ∧
      WritesIn w (markLast element) s (Set.range addr) ∧
      (∀ j, t.mem (addr j) = .inl (lastMatch addr j).val) ∧
      Keep s t ∧ ∀ a, a ∉ Set.range addr → t.mem a = s.mem a := by
  let I (i : ℕ) (d : D) := d.regs 3 = .inl i ∧ Keep s d ∧
    (∀ a, a ∉ Set.range addr → d.mem a = s.mem a) ∧
    ∀ j : Fin n, j.val < i → (∀ k : Fin n, j < k → k.val < i → addr j ≠ addr k) →
      d.mem (addr j) = .inl j.val
  let body : Block := .seq element (.seq (.op (.store 9 3)) (.op (.alu .wordAdd 3 ![3,1])))
  have init : I 0 (s.set 3 (.inl 0)) :=
    ⟨rfl,fun _ h => Function.update_of_ne h.1 _ _,fun _ _ => rfl,fun _ lt => by omega⟩
  have step (i : ℕ) (d : D) (h : I i d) (lt : i < n) :
      ∃ e, ExecWithin w body d e (b+2) ∧ WritesIn w body d (Set.range addr) ∧ I (i+1) e := by
    let j : Fin n := ⟨i,lt⟩
    obtain ⟨idx,keep,rest,last⟩ := h
    obtain ⟨e,run,dest,count,stable,mem⟩ := eval j d keep rest idx
    have ok : real.address w (e.regs 9) = some (addr j) := by
      rw [dest]; simp [real,model,address,room j]
    have store := Exec.store (x := e) (k := w) (addr := 9) (src := 3) ok
      (by rw [count]; exact decide_eq_true (lt.trans fit))
    rw [count] at store
    let z := e.write (addr j) (.inl i)
    have inc := exec_wordAdd (x := z) (dst := 3) (a := 3) (b := 1) (u := i) (v := 1)
      count (((keep.trans stable) 1 (by decide)).trans head.one) (by omega : i+1 < 2^w)
    refine ⟨_,(run.seq (store.seq inc)).within,?_,rfl,?_,?_,?_⟩
    · exact AtOps.seq run.within (WritesIn.read pure) (AtOps.seq store.within
        (WritesIn.store ok ⟨j,rfl⟩) (WritesIn.read rfl))
    · exact fun l hl => (Function.update_of_ne hl.1 _ _).trans (keep.trans stable l hl)
    · intro a outside
      exact (Function.update_of_ne (show a ≠ addr j from fun eq => outside ⟨j,eq.symm⟩) _ _).trans
        ((congrFun mem _).trans (rest _ outside))
    intro k hk final
    by_cases eq : k = j
    · subst k; exact Function.update_self ..
    have earlier : k < j := lt_of_le_of_ne (show k.val ≤ i by omega) eq
    exact (Function.update_of_ne (final j earlier (Nat.lt_succ_self _)) _ _).trans
      ((congrFun mem _).trans (last k earlier (fun l le bound => final l le (by omega))))
  obtain ⟨t,run,writes,_,keep,rest,last⟩ := scanWithWrites 3 2 fit I
    (fun _ _ h => ⟨h.1,(h.2.1 2 (by decide)).trans head.len⟩) init step
  have start := exec_word (s := s) (dst := 3) (Nat.two_pow_pos w)
  refine ⟨t,(start.within.seq run).mono (by rw [show b+2+2 = b+4 by omega]; omega),
    AtOps.seq start.within (WritesIn.read rfl) writes,?_,keep,rest⟩
  intro j
  have result := last (lastMatch addr j) (lastMatch addr j).isLt
    (fun k lt _ eq => (not_le.mpr lt) (le_lastMatch addr j k (eq.symm.trans (lastMatch_key addr j))))
  rwa [lastMatch_key addr j] at result

def groupBy (element : Block) : Block :=
  .seq (markLast element) (update (.seq element (.op (.load 8 9))))

theorem groupBy_spec (head : Bounds s n) (dest : s.regs 4 = .inl p)
    (fit : n < 2^w) (hp : p+n ≤ 2^w) (room : ∀ j, addr j < 2^w)
    (apart : ∀ j, addr j < p ∨ p+n ≤ addr j)
    (pure : readOnly element) (eval : ∀ (j : Fin n) d, Keep s d →
      (∀ a, a ∉ Set.range addr → a < p ∨ p+j.val ≤ a → d.mem a = s.mem a) →
      d.regs 3 = .inl j.val → AddressAt w element addr b j d) :
    ∃ t, ExecWithin w (groupBy element) s t (n*(2*b+10)+6) ∧
      WritesIn w (groupBy element) s (Set.range addr ∪ Set.Ico p (p+n)) ∧
      Indices t p (lastMatch addr) ∧ Keep s t ∧
      ∀ a, a ∉ Set.range addr → a < p ∨ p+n ≤ a → t.mem a = s.mem a := by
  obtain ⟨m,scan,writes,table,k,frame⟩ := markLast_spec head fit room pure
    (fun i d keep rest => eval i d keep (fun a h _ => rest a h))
  have hm : Bounds m n :=
    ⟨(k 1 (by decide)).trans head.one,(k 2 (by decide)).trans head.len⟩
  let z : Fin n → ℕ ⊕ ℝ := fun i => .inl (lastMatch addr i).val
  obtain ⟨t,get,stores,out,stable,rest⟩ := updateCells_spec (z := z) (b := b+1)
    (element := .seq element (.op (.load 8 9)))
    (fun i => decide_eq_true ((lastMatch addr i).isLt.trans fit))
    hm ((k 4 (by decide)).trans dest) fit hp (readOnly.seq pure rfl) (by
      intro j d h
      have prev : Keep m d := h.keep
      obtain ⟨e,run,dst,idx,keep,mem⟩ := eval j d (k.trans prev)
        (fun a ne hi => (h.rest a (by omega)).trans (frame a ne)) h.idx
      have read := exec_read (w := w) (s := e) (dst := 8) (v := z j) dst
        ((congrFun mem _).trans ((h.rest _ (by have := apart j; omega)).trans (table j))) (room j)
        (decide_eq_true ((lastMatch addr j).isLt.trans fit))
      exact ⟨_,run.seq read,rfl,idx,
        fun l hl => (Function.update_of_ne (protected_ne hl).2.1 _ _).trans (keep l hl),mem⟩)
  exact ⟨t,(scan.seq get.within).mono (le_of_eq (by ring)),WritesIn.seq scan writes stores,
    out,k.trans stable,fun a ne hi => (rest a hi).trans (frame a ne)⟩

end MatrixAlgorithms.Kernel

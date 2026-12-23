import Algorithms.Numerics.Approximation.RelativeRoot
import Computation.Algebraic.Array

/-!
# Relative square roots of a stored field array

The destination can coincide with the source or precede it. A disjoint
destination preserves the source. The only stores are the returned entries.
The precision cap b is a bound in the proof, independent of the program.
-/
noncomputable section
namespace RAMLib.Approximation.Root
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic
variable {n p q b w : ℕ} {δ : ℝ} {s : Data real 17} {x : Fin n → ℝ}

private def loadRoot : Code real 17 :=
  .seq (loadAt 0 16 13 10) <| .seq (.op (.copy 1 15))
    (Registers.rename (Registers.initial (by decide : 10 ≤ 17)) relativeCode)

private def update : Code real 17 :=
  .seq loadRoot <| .seq (storeAt 0 16 14 10) (.op (.alu .wordAdd 10 ![10,12]))

def relativeMap : Code real 17 :=
  .seq (.op (.const 10 (.word 0))) (.loop (belowLength 10 11) update)

def mapCost (n b : ℕ) := n * (13*b+42) + 3

/-- The five caller registers are preserved across the entire pass. -/
structure MapInput (n p q : ℕ) (δ : ℝ) (s : Data real 17) : Prop where
  length : s.regs 11 = .inl n
  one : s.regs 12 = .inl 1
  source : s.regs 13 = .inl p
  target : s.regs 14 = .inl q
  tolerance : s.regs 15 = .inr δ

private theorem loadRoot_spec (a : MapInput n p q δ s)
    {i : ℕ} {v : ℝ} (idx : s.regs 10 = .inl i) (room : p+i < 2^w)
    (cell : s.mem (p+i) = .inr v) (nn : 0 ≤ v) (cap : bits δ v ≤ b) (fit : b+1 < 2^w) :
    ∃ t, ExecWithin w loadRoot s t (13*b+37) ∧ t.regs 0 = .inr (relative δ v) ∧
      t.regs 10 = .inl i ∧ MapInput n p q δ t ∧ t.mem = s.mem := by
  let d := ((s.set 16 (.inl (p+i))).set 0 (.inr v)).set 1 (.inr δ)
  have load := exec_loadFieldAt (dst := 0) (tmp := 16) a.source idx room cell
  have cp := exec_realCopy (w := w) (s := (s.set 16 (.inl (p+i))).set 0 (.inr v))
    (a := 15) (b := 1) (u := δ) a.tolerance
  obtain ⟨z,run,val,mem⟩ := relative_spec
    (s := Registers.view (Registers.initial (by decide : 10 ≤ 17)) d)
    (δ := δ) nn rfl rfl (by omega : bits δ v + 1 < 2^w)
  obtain ⟨t,call,eq,keep⟩ := Registers.invoke (x := d) (by decide : 10 ≤ 17) run
  exact ⟨_,(load.seq (cp.seq call)).within.mono (by unfold relativeCost; omega),
    (congrArg (fun y => y.regs 0) eq).trans val, (keep 10 (by decide)).trans idx,
    ⟨(keep 11 (by decide)).trans a.length, (keep 12 (by decide)).trans a.one,
      (keep 13 (by decide)).trans a.source, (keep 14 (by decide)).trans a.target,
      (keep 15 (by decide)).trans a.tolerance⟩, (congrArg Data.mem eq).trans mem⟩

theorem relativeMap_spec (a : MapInput n p q δ s)
    (input : ∀ j, s.mem (p+j.val) = .inr (x j)) (nn : ∀ j, 0 ≤ x j)
    (cap : ∀ j, bits δ (x j) ≤ b) (precision : b+1 < 2^w)
    (len : n < 2^w) (src : p+n ≤ 2^w) (dst : q+n ≤ 2^w) (sep : q ≤ p ∨ p+n ≤ q) :
    ∃ t, ExecWithin w relativeMap s t (mapCost n b) ∧
      WritesIn w relativeMap s (Set.Ico q (q+n)) ∧ MapInput n p q δ t ∧
      (∀ j, t.mem (q+j.val) = .inr (relative δ (x j))) ∧
      ∀ u, u < q ∨ q+n ≤ u → t.mem u = s.mem u := by
  let I (i : ℕ) (d : Data real 17) :=
    MapInput n p q δ d ∧ d.regs 10 = .inl i ∧
    (∀ j : Fin n, j.val < i → d.mem (q+j.val) = .inr (relative δ (x j))) ∧
    ∀ u, u < q ∨ q+i ≤ u → d.mem u = s.mem u
  have start : I 0 (s.set 10 (.inl 0)) :=
    ⟨⟨a.length,a.one,a.source,a.target,a.tolerance⟩,rfl,fun _ h => by omega,fun _ _ => rfl⟩
  have step (i d) (h : I i d) (hi : i < n) :
      ∃ e, ExecWithin w update d e (13*b+40) ∧
        WritesIn w update d (Set.Ico q (q+n)) ∧ I (i+1) e := by
    let j : Fin n := ⟨i,hi⟩
    obtain ⟨ready,idx,done,rest⟩ := h
    have cell : d.mem (p+i) = .inr (x j) := (rest _ (by omega)).trans (input j)
    obtain ⟨t,run,val,index,next,mem⟩ := loadRoot_spec ready idx (by omega : p+i < 2^w)
      cell (nn j) (cap j) precision
    let z := (t.set 16 (.inl (q+i))).write (q+i) (.inr (relative δ (x j)))
    have store := exec_storeFieldAt (tmp := 16) next.target index (by omega : q+i < 2^w)
      (by decide : (0 : Fin 17) ≠ 16) val
    have inc := exec_wordAdd (x := z) (dst := 10) (a := 10) (b := 12) (u := i) (v := 1)
      index next.one (by omega : i+1 < 2^w)
    refine ⟨_,(run.seq (store.seq inc).within).mono (by omega),?_,
      ⟨next.length,next.one,next.source,next.target,next.tolerance⟩,rfl,?_,?_⟩
    · exact AtOps.seq run (WritesIn.read (by decide)) (AtOps.seq store.within
        (writesAt next.target index (by omega) (by simp [hi])) (WritesIn.read rfl))
    · intro k hk
      by_cases same : k = j
      · subst k
        exact Function.update_self ..
      have ne : k.val ≠ i := fun h => same (Fin.ext h)
      exact (Function.update_of_ne (by omega : q+k.val ≠ q+i) _ _).trans
        ((congrFun mem _).trans (done k (by omega)))
    · intro u outside
      exact (Function.update_of_ne (by omega : u ≠ q+i) _ _).trans
        ((congrFun mem _).trans (rest u (by omega)))
  obtain ⟨t,pass,writes,ready,_,all,rest⟩ := scanWithWrites 10 11 len I
    (fun _ _ h => ⟨h.2.1,h.1.length⟩) start step
  have init := exec_word (s := s) (dst := 10) (Nat.two_pow_pos w)
  exact ⟨_,(init.within.seq pass).mono (by unfold mapCost; rw [show 13*b+40+2 = 13*b+42 by omega]; omega),
    AtOps.seq init.within (WritesIn.read rfl) writes,ready,fun j => all j j.isLt,rest⟩

end RAMLib.Approximation.Root

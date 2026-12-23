module
public import Algorithms.Machine.Traversal.UnionFind
public import Algorithms.Machine.Algebraic.Select

/-! Write the indicator of the set containing a specified element.
The output is an array of field entries, suitable for vector kernels. -/
@[expose] public section
noncomputable section
namespace RAMLib.Algebraic.UnionFind
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Sequence
variable {n p q w : ℕ} {s : Data real 24} {d : DisjointSets n}

def mark : Code real 24 :=
  .seq (.op (.copy 10 3)) <| .seq (find 10 12) <| .seq (.op (.const 15 (.rational 0))) <|
  .seq (setBitIf (.test .wordEq ![10,16]) 15 true) <|
  .seq (storeAt 15 8 21 3) (.op (.alu .wordAdd 3 ![3,1]))

def component : Code real 24 :=
  .seq (find 16 12) <| .seq (.op (.const 3 (.word 0))) (.loop (belowLength 3 17) mark)

def componentTime (n : ℕ) := findTime n+(1+(n*(findTime n+9)+2))

def indicator (d : DisjointSets n) (r i : Fin n) : ℝ := if d.rep i = d.rep r then 1 else 0

theorem component_spec (r : Fin n) (h : Table d p w s) (root : s.regs 16 = .inl r.val)
    (one : s.regs 1 = .inl 1) (dest : s.regs 21 = .inl q) (safe : p+n ≤ q) (space : q+n ≤ 2^w) :
    ∃ t, ExecWithin w component s t (componentTime n) ∧
      (∀ i : Fin n, t.mem (q+i.val) = .inr (indicator d r i)) ∧
      ∀ a, a < q ∨ q+n ≤ a → t.mem a = s.mem a := by
  obtain ⟨u,first,rep,_,fr⟩ := find_spec (z := 12) (by unfold Slots; decide) r h root
  have wide := h.wide
  let I (k : ℕ) (v : Data real 24) := v.regs 3 = .inl k ∧ v.regs 1 = .inl 1 ∧
    v.regs 16 = .inl (d.rep r).val ∧ v.regs 21 = .inl q ∧ Table d p w v ∧
    (∀ i : Fin n, i.val < k → v.mem (q+i.val) = .inr (indicator d r i)) ∧
    ∀ a, a < q ∨ q+k ≤ a → v.mem a = s.mem a
  have start : I 0 (u.set 3 (.inl 0)) :=
    ⟨rfl,(fr.reg 1 (by decide)).trans one,rep,(fr.reg 21 (by decide)).trans dest,
      h.keep (fr.reg 17 (by decide)) (fr.reg 18 (by decide)) fr.mem_eq,
      fun _ hi => (Nat.not_lt_zero _ hi).elim,fun i _ => fr.mem i (by simp)⟩
  have next (k v) (g : I k v) (lt : k < n) :
      ∃ t, ExecWithin w mark v t (findTime n+7) ∧ I (k+1) t := by
    obtain ⟨cur,unit,key,ptr,tab,out,rest⟩ := g
    let i : Fin n := ⟨k,lt⟩
    have move := exec_copy (dst := 10) cur (by omega : k < 2^w)
    let a := v.set 10 (.inl k)
    have ready : Table d p w a := tab.keep rfl rfl rfl
    obtain ⟨b,run,here,_,f⟩ := find_spec (v := 10) (z := 12) (by unfold Slots; decide) i ready rfl
    let c := b.set 15 (.inr 0)
    have cmp := wordEq_eval (s := c) (a := 10) (b := 16) (by omega : (d.rep i).val < 2^w)
      (by omega : (d.rep r).val < 2^w) here ((f.reg 16 (by decide)).trans key)
    obtain ⟨z,set,val,g⟩ := setBitIf_spec (i := 15) (x := 0) true cmp rfl
    have prog : ExecWithin w (.seq (.op (.copy 10 3)) (.seq (find 10 12)
        (.seq (.op (.const 15 (.rational 0))) (setBitIf (.test .wordEq ![10,16]) 15 true))))
        v z (1+(findTime n+(1+2))) := move.within.seq (run.seq (exec_zero.within.seq set.within))
    have eq : z.mem = v.mem := g.mem_eq.trans f.mem_eq
    have addr := (Frame.saved prog 21 (by decide)).trans ptr
    have idx := (Frame.saved prog 3 (by decide)).trans cur
    have one' := (Frame.saved prog 1 (by decide)).trans unit
    have data : z.regs 15 = .inr (indicator d r i) := by simpa [indicator,Fin.val_inj] using val
    have put := exec_storeFieldAt (tmp := 8) addr idx (by omega : q+k < 2^w) (by decide) data
    let y := (z.set 8 (.inl (q+k))).write (q+k) (.inr (indicator d r i))
    have inc := exec_wordAdd (x := y) (dst := 3) (a := 3) (b := 1) idx one' (by omega : k+1 < 2^w)
    have same (j : ℕ) (hj : j ≠ q+k) : y.mem j = v.mem j :=
      (Function.update_of_ne hj _ _).trans (congrFun eq j)
    refine ⟨_,(move.within.seq (run.seq (exec_zero.within.seq (set.within.seq
      (put.within.seq inc.within))))).mono (by omega),rfl,one',
      (Frame.saved prog 16 (by decide)).trans key,addr,
      ⟨(Frame.saved prog 17 (by decide)).trans tab.len,(Frame.saved prog 18 (by decide)).trans tab.base,
        wide,tab.room,fun j => (same (p+j.val) (by omega)).trans (tab.data j)⟩,?_,?_⟩
    · intro j hj
      by_cases he : j = i
      · subst j; exact Function.update_self ..
      have ne : j.val ≠ k := fun e => he (Fin.ext e)
      exact (same (q+j.val) (by omega)).trans (out j (by omega))
    exact fun j hj => (same j (by omega)).trans (rest j (by omega))
  obtain ⟨t,run,_,_,_,_,_,out,rest⟩ := scan 3 17 (by omega : n < 2^w) I
    (fun _ _ g => ⟨g.1,g.2.2.2.2.1.len⟩) start next
  exact ⟨t,first.seq ((exec_word (Nat.two_pow_pos w)).within.seq run),fun i => out i i.isLt,rest⟩

end RAMLib.Algebraic.UnionFind

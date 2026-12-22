import Algorithms.Laplacian.Sampling.Quantile.Theory.Basic
import Algorithms.Matrix.Core.Bisection
import Algorithms.Matrix.Vector.Update

/-! One forward pass stores the upper endpoints. Cumulative zero is implicit.
The same loop body wrapper also fills index arrays with variable-cost searches. -/
namespace GraphAlgorithms.Quantile.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {n w p q b : ℕ} {s d : D}

abbrev Live (j : Reg) := j ≠ 3 ∧ (j.val < 7 ∨ 15 ≤ j.val)
def Kept (s d : D) := ∀ j, Live j → d.regs j = s.regs j

structure State (s : D) (p : ℕ) (out : Fin n → ℕ ⊕ ℝ) (acc : ℕ → ℝ)
    (i : ℕ) (d : D) : Prop where
  keep : Kept s d
  idx : d.regs 3 = .inl i
  value : d.regs 7 = .inr (acc i)
  done : ∀ j : Fin n, j.val < i → d.mem (p+j.val) = out j
  rest : Outside s d p i

theorem fill {element : Block} {out : Fin n → ℕ ⊕ ℝ} {acc : ℕ → ℝ}
    (valid : ∀ i, admissible w (out i) = true) (h : Bounds s n)
    (dst : s.regs 4 = .inl p) (start : s.regs 7 = .inr (acc 0)) (fit : n < 2^w)
    (room : p+n ≤ 2^w)
    (step : ∀ (j : Fin n) d, State s p out acc j.val d →
      ∃ e, ExecWithin w element d e b ∧ e.regs 8 = out j ∧ e.regs 7 = .inr (acc (j.val+1)) ∧
        e.regs 3 = .inl j.val ∧ Kept d e ∧ e.mem = d.mem) :
    ∃ t, ExecWithin w (update element) s t (1+(n*(b+3+2)+2)) ∧
      (∀ i : Fin n, t.mem (p+i.val) = out i) ∧ t.regs 7 = .inr (acc n) ∧
      Kept s t ∧ Outside s t p n := by
  have init : State s p out acc 0 (s.set 3 (.inl 0)) :=
    ⟨fun j hj => Function.update_of_ne hj.1 _ _,rfl,start,fun j hj => by omega,fun _ _ => rfl⟩
  let body : Block := .seq element (.seq (storeAt 8 10 4 3) (.op (.alu .wordAdd 3 ![3,1])))
  have next (i d) (hd : State s p out acc i d) (hi : i < n) :
      ∃ t, ExecWithin w body d t (b+3) ∧ State s p out acc (i+1) t := by
    let j : Fin n := ⟨i,hi⟩
    obtain ⟨e,run,val,sum,idx,keep,mem⟩ := step j d hd
    have saved : Kept s e := fun x hx => (keep x hx).trans (hd.keep x hx)
    have base := (saved 4 (by decide)).trans dst
    have one := (saved 1 (by decide)).trans h.one
    have store := exec_storeAt (src := 8) (tmp := 10) base idx (by omega : p+j.val < 2^w)
      (by decide) (by rw [val]; exact valid j)
    rw [val] at store
    let a := (e.set 10 (.inl (p+i))).write (p+i) (out j)
    have inc := exec_wordAdd (x := a) (a := 3) (b := 1) (dst := 3) (u := i) (v := 1)
      (by exact idx) (by exact one) (by omega : i+1 < 2^w)
    refine ⟨_,run.seq (store.seq inc).within,?_,rfl,sum,?_,?_⟩
    · intro x hx
      have ne : x ≠ 10 := by rintro rfl; revert hx; decide
      simp [a,Data.write,Data.set,hx.1,ne,saved x hx]
    · intro k hk
      by_cases eq : k = j
      · subst k; simp [a,Data.set,Data.write,j]
      have diff : k.val ≠ i := fun e => eq (Fin.ext e)
      simp [a,Data.write,Data.set,Function.update_of_ne (show p+k.val ≠ p+i by omega),mem,hd.done k (by omega)]
    intro k hk
    simp [a,Data.write,Data.set,show k ≠ p+i by omega,mem,hd.rest k (by omega)]
  obtain ⟨t,loop,z⟩ := scan 3 2 fit (State s p out acc)
    (fun i d hd => ⟨hd.idx,(hd.keep 2 (by decide)).trans h.len⟩) init next
  exact ⟨_,(exec_word (Nat.two_pow_pos w)).within.seq loop,fun i => z.done i i.isLt,
    z.value,z.keep,z.rest⟩

def addWeight : Block :=
  .seq (loadAt 8 8 15 3) <|
  .seq (.op (.alu .add 7 ![7,8])) (.op (.copy 8 7))

def cumulative : Block :=
  .seq (.op (.const 7 (.rational 0))) (update addWeight)

def cdf (v : Vec n) : Vec n := fun i => cum v (i.val+1)

theorem cumulative_spec {v : Vec n} (h : Bounds s n) (dst : s.regs 4 = .inl p)
    (src : s.regs 15 = .inl q) (data : Holds s q v) (sep : q+n ≤ p) (fit : p+n < 2^w) :
    ∃ t, ExecWithin w cumulative s t (9*n+4) ∧ Holds t p (cdf v) ∧
      t.regs 7 = .inr (cum v n) ∧ Kept s t ∧ Outside s t p n := by
  let a := s.set 7 (.inr 0)
  have step (j : Fin n) (d : D)
      (hd : State a p (fun i => .inr (cdf v i)) (cum v) j.val d) :
      ∃ e, ExecWithin w addWeight d e 4 ∧ e.regs 8 = .inr (cdf v j) ∧
        e.regs 7 = .inr (cum v (j.val+1)) ∧ e.regs 3 = .inl j.val ∧ Kept d e ∧ e.mem = d.mem := by
    have cell := (hd.rest (q+j.val) (by omega)).trans (data j)
    have load := exec_loadFieldAt (dst := 8) (tmp := 8) ((hd.keep 15 (by decide)).trans src)
      hd.idx (by omega : q+j.val < 2^w) cell
    let b := (d.set 8 (.inl (q+j.val))).set 8 (.inr (v j))
    have add := exec_add (s := b) (dst := 7) (a := 7) (b := 8) (x := cum v j.val)
      (y := v j) (w := w) hd.value rfl
    let c := b.set 7 (.inr (cum v j.val + v j))
    have mv : Exec (M := real) w (.op (.copy 8 7)) c
        (c.set 8 (.inr (cum v j.val + v j))) 1 := by
      apply Cslib.Program.Exec.op
      change (Op.copy (M := real) 8 7).eval w c = _
      simp [Op.eval,real,model,Data.move,admissible,c,Data.set]
    rw [cdf,succ]
    refine ⟨_,(load.seq (add.seq mv)).within,rfl,rfl,hd.idx,?_,rfl⟩
    intro i hi
    have ne : i ≠ 7 ∧ i ≠ 8 := by constructor <;> rintro rfl <;> revert hi <;> decide
    simp [b,c,Data.set,ne.1,ne.2]
  have zero : a.regs 7 = .inr (cum v 0) := by rw [first]; rfl
  obtain ⟨t,run,out,total,keep,mem⟩ := fill (s := a) (p := p)
    (out := fun i => .inr (cdf v i)) (fun _ => rfl) ⟨h.one,h.len⟩ dst zero
    (by omega) fit.le step
  rw [show 9*n+4 = 1+(1+(n*(4+3+2)+2)) by omega]
  refine ⟨_,exec_zero.within.seq run,out,total,?_,mem⟩
  intro i hi
  exact (keep i hi).trans (Function.update_of_ne (show i ≠ 7 by rintro rfl; revert hi; decide) _ _)

end
end GraphAlgorithms.Quantile.Machine

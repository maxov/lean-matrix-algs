module
public import Algorithms.Machine.Parameters.Index
public import Algorithms.Machine.Parameters.Bits
public import Algorithms.Machine.Randomness.Online.Simulation.Sequence

/-! Compile polylogarithmically many adaptive calls to one counted loop.
The bound is evaluated once and retained in the argument bank. -/
@[expose] public section
noncomputable section
namespace RAMLib.Parameters
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic Registers Online
variable {α : Type} {p r q : ℕ} {E : Context α p} {a b : α → Flat.Block r}
open RAMLib.Algebraic Growth

namespace Counter
variable {x : α} {le : r ≤ q} {d : Slots p r q} {i n w : ℕ} {u : State r} {v : State q}

def init (d : Slots p r q) (c : CPU q) : CPU q :=
  .seq c (.seq (.op (.const d.idx (.word 0))) (.op (.const d.one (.word 1))))

def inc (d : Slots p r q) : CPU q := .op (.alu .wordAdd d.idx ![d.idx,d.one])

theorem start {c : CPU q} {m : ℕ} (h : Linked E x le u v) (fit : 1 < 2^w)
    (run : ∃ t, ExecWithin w c v t m ∧ t.regs d.len = .inl n ∧ Keeps (r+p+1) v t) :
    ∃ t, ExecWithin w (init d c) v t (m+2) ∧ Ready E x le d n 0 u t := by
  obtain ⟨t,ex,val,k⟩ := run
  have di := d.i
  have dl := d.l
  have ds := d.o
  have ne : d.idx ≠ d.one := by simp only [Ne,Fin.ext_iff]; omega
  have ln : d.len ≠ d.one := by simp only [Ne,Fin.ext_iff]; omega
  have li : d.len ≠ d.idx := by simp only [Ne,Fin.ext_iff]; omega
  have next := ((h.keep (k.mono (by omega))).scratch d.idx (by omega) (.inl 0)).scratch
    d.one (by omega) (.inl 1)
  exact ⟨_,ex.seq ((exec_word (Nat.two_pow_pos w)).seq (exec_word fit)).within,next,
    by simp [Data.set,ne],by simp [Data.set,ln,li,val],by simp [Data.set]⟩

theorem tick (h : Ready E x le d n i u v) (lt : i < n) (fit : n < 2^w) :
    ∃ t, ExecWithin w (inc d) v t 1 ∧ Ready E x le d n (i+1) u t := by
  have di := d.i
  have dl := d.l
  have ds := d.o
  have ne : d.one ≠ d.idx := by simp only [Ne,Fin.ext_iff]; omega
  have li : d.len ≠ d.idx := by simp only [Ne,Fin.ext_iff]; omega
  exact ⟨_,(exec_wordAdd h.idx h.one (by omega : i+1 < 2^w)).within,
    h.toLinked.scratch d.idx di.ge _,by simp [Data.set],by simp [Data.set,li,h.len],
    by simp [Data.set,ne,h.one]⟩

theorem budget {n a b c k : ℕ} (i : a+4 ≤ k) (j : b+c+6 ≤ k) :
    time n a+2+(time n b*(time n c+1+2)+2) ≤ time n k := by
  have small : time n c+1+2 ≤ time n (c+4) := by
    rw [Nat.add_assoc]
    exact (Nat.add_le_add_left (const_le_time (by decide : 1+2 ≤ 3)) _).trans
      (time_add (by omega) (by omega))
  have mul := (Nat.mul_le_mul_left (time n b) small).trans (time_mul le_rfl)
  have term := (Nat.add_le_add mul (const_le_time (by decide : 2 ≤ 2))).trans
    (time_add (by omega : b+(c+4) < b+c+5) (by omega))
  exact (Nat.add_le_add ((Nat.add_le_add_left (const_le_time (by decide : 2 ≤ 2)) _).trans
    (time_add (by omega : a < a+3) (by omega))) term).trans
    (time_add (by omega) (by omega))

end Counter

open Counter

theorem Uniform.sequence {n : α → ℕ} (body : α → ℕ → Flat.Block r) (first : ℕ)
    (count : Word E n) (small : Logarithmic E.size n)
    (run : Uniform (E.indexed n) (fun j => body j.1 (first+j.2.val))) :
    Uniform E (fun x => Flat.Block.sequence (body x) first (n x)) := by
  obtain ⟨a,ha⟩ := count.eval
  obtain ⟨b,hb⟩ := log_time small
  obtain ⟨c,hc⟩ := run
  obtain ⟨l,hl⟩ := fits (count.poly.max (Polynomial.const 1))
  let k := a+b+c+l+6
  refine ⟨k,fun q room => ?_⟩
  unfold k at room
  have le : r ≤ q := by omega
  let d : Slots p r q :=
    ⟨⟨r+p,by omega⟩,⟨r+p+1,by omega⟩,⟨r+p+2,by omega⟩,rfl,rfl,rfl⟩
  obtain ⟨setup,hs⟩ := ha q r (r+p+1) (by omega) (by omega)
  obtain ⟨call,hcall⟩ := hc q (by omega)
  refine ⟨.seq (.cpu (Counter.init d setup)) (.loop (belowLength d.idx d.len)
    (.seq call (.cpu (inc d)))),fun x s wide => ?_⟩
  have wide' (i : ℕ) (h : i ≤ k) := (width_mono h).trans wide
  obtain ⟨fit,one⟩ := max_lt_iff.mp (hl x _ (wide' l (by unfold k; omega)))
  have each (i : ℕ) (lt : i < n x) :
      Flat.Sim s (Ready E x le d (n x) i) (body x (first+i)) call
        (time (E.size x) c) (time (E.size x) c) := by
    rw [ready_iff lt]
    exact hcall ⟨x,i,lt⟩ s (wide' c (by unfold k; omega))
  have sim := Flat.Sim.sequence (Ready E x le d (n x)) (body := body x) (start := first)
    (init := Counter.init d setup) (inc := inc d) (f := belowLength d.idx d.len)
    (R := Linked E x le) (M := time (E.size x) a+2) (N := 1)
    (fun _ v h => Counter.start h one (hs x _ (wide' a (by unfold k; omega)) v h.args))
    (fun _ hi _ _ h => wordLt_eval (hi.trans_lt fit) fit h.idx h.len)
    each (fun _ lt _ _ h => tick h lt fit) (fun _ _ h => h.toLinked)
  refine sim.mono (time_mono (by unfold k; omega)) ?_
  refine le_trans ?_ (Counter.budget (a := a) (b := b) (c := c) (by unfold k; omega)
    (by unfold k; omega))
  exact Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hb x)) _) _

end RAMLib.Parameters

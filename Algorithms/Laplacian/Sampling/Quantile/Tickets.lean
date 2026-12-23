import Algorithms.Laplacian.Sampling.Quantile.Cumulative
import Algorithms.Laplacian.Sampling.Quantile.Theory.Ticket

/-! Search the same cumulative table for a batch of independent tickets.
The table length and the number of draws can be different. -/
noncomputable section
namespace GraphAlgorithms.Quantile.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Random
variable {n k R w p q r : ℕ} {v : Vec n} {s : D}

private def threshold : Block :=
  .seq (loadAt 13 13 5 3) <| .seq (.op (.alu .toField 13 ![13])) <|
  .seq (.op (.alu .div 13 ![13,17])) <| .seq (.op (.alu .mul 13 ![13,7]))
    (.op (.copy 2 15))

def findTicket : Block :=
  .seq threshold (.seq (Bisection.search false) (.op (.copy 2 16)))

structure SearchArgs (s : D) (n k R q r : ℕ) : Prop extends Bounds s k where
  src : s.regs 5 = .inl q
  table : s.regs 6 = .inl r
  size : s.regs 15 = .inl n
  count : s.regs 16 = .inl k
  resolution : s.regs 17 = .inr R

theorem findTicket_spec (args : SearchArgs s n k R q r)
    (total : s.regs 7 = .inr (cum v n)) (keys : Holds s r (cdf v))
    (hn : 0 < n) (nn : ∀ e, 0 ≤ v e) (pos : 0 < ∑ e, v e)
    (j : Fin R) {i : ℕ} (index : s.regs 3 = .inl i) (bit : s.mem (q+i) = .inl j.val)
    (cap : q+i < 2^w) (room : r+n ≤ 2^w) (fit : 2*n < 2^w)
    (len : k < 2^w) (radix : R < 2^w) :
    ∃ t, ExecWithin w findTicket s t (10*Nat.clog 2 n+12) ∧
      t.regs 8 = .inl (ticket hn v j).val ∧ t.regs 7 = s.regs 7 ∧
      t.regs 3 = .inl i ∧ Kept s t ∧ t.mem = s.mem := by
  have hj := j.isLt.trans radix
  have nz : (R:ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt).ne'
  have read := exec_loadWordAt (dst := 13) (tmp := 13) args.src index cap hj bit
  let a := (s.set 13 (.inl (q+i))).set 13 (.inl j.val)
  let b := a.set 13 (.inr j.val)
  let c := b.set 13 (.inr (point j))
  let d := c.set 13 (.inr (point j * cum v n))
  let e := d.set 2 (.inl n)
  have init : Exec w threshold s e 6 := by
    exact read.seq <| thenDo 3 (exec_toField (i := j.val) rfl hj) <|
      thenDo 2 (exec_div (x := (j.val:ℝ)) (y := (R:ℝ)) rfl (by exact args.resolution) nz) <|
      thenDo 1 (exec_mul (x := point j) (y := cum v n) rfl (by exact total))
        (exec_copy (n := n) (by exact args.size) (by omega))
  have sorted : Bisection.Keys false w n (fun a => cum v (a+1)) e :=
    ⟨r,args.table,room,fun a ha => keys ⟨a,ha⟩⟩
  obtain ⟨f,run,out,frame⟩ := Bisection.locate sorted args.one rfl
    (x := point j * cum v n) rfl fit (i := ticket hn v j) (fun l _ => ticket_cut hn nn pos j l)
  have copy := exec_copy (dst := 2) ((frame.reg 16 (by decide)).trans args.count) len
  have exec : ExecWithin w findTicket s (f.set 2 (.inl k)) (10*Nat.clog 2 n+12) := by
    rw [show 10*Nat.clog 2 n+12 = 6+(10*Nat.clog 2 n+5+1) by omega]
    exact init.within.seq (run.seq copy.within)
  have keep := Frame.scratch exec {j | j = 2 ∨ (8 ≤ j.val ∧ j.val ≤ 14)} (by decide)
  refine ⟨_,exec,out,keep.reg 7 (by decide),(keep.reg 3 (by decide)).trans index,?_,keep.mem_eq⟩
  intro l hl
  by_cases h : l = 2
  · subst l
    exact args.len.symm
  exact keep.reg l (fun bad => bad.elim h (fun b => by rcases hl.2 with g|g <;> omega))

/-- Each returned index has strictly positive score. The same proof covers
tied keys and zero weights, including a leading plateau at ticket zero. -/
theorem tickets_spec (args : SearchArgs s n k R q r) (out : s.regs 4 = .inl p)
    (total : s.regs 7 = .inr (cum v n)) (keys : Holds s r (cdf v))
    (hn : 0 < n) (nn : ∀ e, 0 ≤ v e) (pos : 0 < ∑ e, v e)
    (x : Fin k → Fin R) (tape : ∀ i, s.mem (q+i.val) = .inl (x i).val)
    (cap : q+k ≤ p) (space : r+n ≤ p) (room : p+k < 2^w) (fit : 2*n < 2^w)
    (radix : R < 2^w) :
    ∃ t, ExecWithin w (update findTicket) s t (k*(10*Nat.clog 2 n+17)+3) ∧
      (∀ i, t.mem (p+i.val) = .inl (ticket hn v (x i)).val ∧ 0 < v (ticket hn v (x i))) ∧
      t.regs 7 = .inr (cum v n) ∧ Kept s t ∧ Outside s t p k := by
  let acc := fun _ : ℕ => cum v n
  let z := fun i => Sum.inl (β := ℝ) (ticket hn v (x i)).val
  have step (j : Fin k) (d : D) (h : State s p z acc j.val d) :
      ∃ e, ExecWithin w findTicket d e (10*Nat.clog 2 n+12) ∧ e.regs 8 = z j ∧
        e.regs 7 = .inr (acc (j.val+1)) ∧ e.regs 3 = .inl j.val ∧ Kept d e ∧ e.mem = d.mem := by
    have ptr : SearchArgs d n k R q r :=
      ⟨⟨(h.keep _ (by decide)).trans args.one,(h.keep _ (by decide)).trans args.len⟩,
       (h.keep _ (by decide)).trans args.src,(h.keep _ (by decide)).trans args.table,
       (h.keep _ (by decide)).trans args.size,(h.keep _ (by decide)).trans args.count,
       (h.keep _ (by decide)).trans args.resolution⟩
    obtain ⟨e,run,data,sum,idx,keep,mem⟩ := findTicket_spec ptr h.value
      (fun i => (h.rest _ (.inl (by omega))).trans (keys i)) hn nn pos (x j) h.idx
      ((h.rest _ (.inl (by omega))).trans (tape j)) (by omega) (by omega) fit (by omega) radix
    exact ⟨e,run,data,sum.trans h.value,idx,keep,mem⟩
  obtain ⟨t,run,data,sum,keep,mem⟩ := fill (s := s) (p := p) (out := z) (acc := acc)
    (fun i => decide_eq_true ((ticket hn v (x i)).isLt.trans (by omega : n < 2^w)))
    args.toBounds out total (by omega) room.le step
  exact ⟨_,run.mono (by apply le_of_eq; ring),fun i => ⟨data i,ticket_positive hn nn pos _⟩,sum,keep,mem⟩

end GraphAlgorithms.Quantile.Machine

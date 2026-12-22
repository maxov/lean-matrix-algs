import Algorithms.Laplacian.Sampling.Quantile.Cumulative

namespace GraphAlgorithms.Quantile.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {w p q r : ℕ} {s : D} {a : Input} {b : Bool}

theorem grid (a : Input) (i : ℕ) (hi : i ≤ a.n) : cum (a.weight true) i = ↑i := by
  induction i with
  | zero => rw [first,Nat.cast_zero]
  | succ i ih =>
    rw [succ _ (⟨i,hi⟩ : Fin a.n)]
    simp only [ih (by omega)]
    simp [Input.weight]

def lookup (b : Bool) : Block :=
  .seq (loadAt 13 13 5 3) <|
  .seq (.op (.alu .mul 13 ![13,7])) (Bisection.search b)

def key (a : Input) (b : Bool) (j : ℕ) := cum (a.weight b) (j+1)

def price (n : ℕ) := 1+(n*((10*Nat.clog 2 n+8)+3+2)+2)

theorem phase (h : Bounds s a.n) (dst : s.regs 4 = .inl p)
    (src : s.regs 5 = .inl q) (tape : Holds s q (a.tape b)) (sep : q+a.n ≤ p)
    (table : b = false → ∃ r, s.regs 6 = .inl r ∧ r+a.n ≤ p ∧ Holds s r (cdf a.w))
    (total : s.regs 7 = .inr (cum (a.weight b) a.n))
    (fit : 2*a.n < 2^w) (room : p+a.n ≤ 2^w) :
    ∃ t, ExecWithin w (update (lookup b)) s t (price a.n) ∧
      (∀ i : Fin a.n, t.mem (p+i.val) = .inl (a.pick b i).val) ∧
      Kept s t ∧ Outside s t p a.n := by
  let acc := fun _ : ℕ => cum (a.weight b) a.n
  let z := fun i => Sum.inl (β := ℝ) (a.pick b i).val
  have step (j : Fin a.n) (d : D) (hd : State s p z acc j.val d) :
      ∃ e, ExecWithin w (lookup b) d e (10*Nat.clog 2 a.n+8) ∧ e.regs 8 = z j ∧
        e.regs 7 = .inr (acc (j.val+1)) ∧ e.regs 3 = .inl j.val ∧ Kept d e ∧ e.mem = d.mem := by
    have keys : Bisection.Keys b w a.n (key a b) d := by
      cases b
      · obtain ⟨r,ptr,le,data⟩ := table rfl
        change ∃ r, d.regs 6 = .inl r ∧ r+a.n ≤ 2^w ∧
          ∀ i, i < a.n → d.mem (r+i) = .inr (key a false i)
        exact ⟨r,(hd.keep 6 (by decide)).trans ptr,by omega,
          fun i hi => (hd.rest _ (by omega)).trans (data ⟨i,hi⟩)⟩
      exact fun i hi => grid a _ hi
    let x := a.tape b j
    let y := cum (a.weight b) a.n
    let u := (d.set 13 (.inl (q+j.val))).set 13 (.inr x)
    let v := u.set 13 (.inr (x*y))
    have get := exec_loadFieldAt (dst := 13) (tmp := 13) ((hd.keep 5 (by decide)).trans src)
      hd.idx (by omega : q+j.val < 2^w) ((hd.rest _ (by omega)).trans (tape j))
    have scale := exec_mul (s := u) (a := 13) (b := 7) (dst := 13)
      (x := x) (y := y) (w := w) rfl hd.value
    obtain ⟨e,run,out,_⟩ := Bisection.locate (s := v) (keys.keep rfl rfl)
      ((hd.keep 1 (by decide)).trans h.one) ((hd.keep 2 (by decide)).trans h.len)
      (x := x*y) rfl fit (i := a.pick b j)
      (fun m _ => cut _ (a.positive b) (a.pick_spec b j) m)
    have exec : ExecWithin w (lookup b) d e (10*Nat.clog 2 a.n+8) := by
      rw [show 10*Nat.clog 2 a.n+8 = 2+(1+(10*Nat.clog 2 a.n+5)) by omega]
      exact get.within.seq (scale.within.seq run)
    have f := Frame.scratch exec {j | 8 ≤ j.val ∧ j.val ≤ 14} (by cases b <;> decide)
    refine ⟨_,exec,out,(f.reg 7 (by decide)).trans hd.value,(f.reg 3 (by decide)).trans hd.idx,
      fun i hi => f.reg i ?_,f.mem_eq⟩
    exact fun h => (hi.2.elim (fun l => (show i.val < 8 by omega).not_ge h.1)
      fun g => (show 14 < i.val by omega).not_ge h.2)
  obtain ⟨t,run,out,_,keep,rest⟩ := fill (out := z) (acc := acc)
    (fun i => decide_eq_true ((a.pick b i).isLt.trans (by omega))) h dst total
    (by omega) room step
  exact ⟨_,run,out,keep,rest⟩

end
end GraphAlgorithms.Quantile.Machine

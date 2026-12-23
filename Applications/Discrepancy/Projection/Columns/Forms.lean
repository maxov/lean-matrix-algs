import Applications.Discrepancy.Projection.Columns.Add

/-! A single pass over the projected column and the corresponding
column in the energy product. -/
namespace MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns
open Matrix MatrixAlgorithms MatrixAlgorithms.Dense
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n d p q r w b i j k : ℕ} {s t a : X}
    {J : Matrix (Fin n) (Fin d) ℚ} {v : Fin d → ℚ}
    {E P : Matrix (Fin d) (Fin d) ℚ} {c : Fin d}

structure Inputs (s : X) (w p q r : ℕ) (J : Matrix (Fin n) (Fin d) ℚ)
    (v : Fin d → ℚ) (E P : Matrix (Fin d) (Fin d) ℚ) : Prop where
  one : s.regs 25 = .inl 1
  rows : s.regs 26 = .inl n
  cols : s.regs 27 = .inl d
  ptr : s.regs 38 = .inl p
  ker : s.regs 39 = .inl q
  cost : s.regs 40 = .inl r
  proj : ArrayAt s w p (flat P)
  jp : ArrayAt s w q (flat (J*P))
  ep : ArrayAt s w r (flat (E*P))
  wt : ArrayAt s w 1 v
  hn : n < 2^w

theorem Inputs.hd (h : Inputs s w p q r J v E P) : d < 2^w :=
  (Nat.le_add_left ..).trans_lt h.wt.fit

theorem Inputs.keep (h : Inputs s w p q r J v E P) (f : High s t) (m : t.mem = s.mem) :
    Inputs t w p q r J v E P :=
  ⟨(f 25 (by decide)).trans h.one,(f 26 (by decide)).trans h.rows,
   (f 27 (by decide)).trans h.cols,(f 38 (by decide)).trans h.ptr,
   (f 39 (by decide)).trans h.ker,(f 40 (by decide)).trans h.cost,
   h.proj.keep m,h.jp.keep m,h.ep.keep m,h.wt.keep m,h.hn⟩

def terms : Prog :=
  .seq (fetch 38 42) <| .seq (loadAt 9 11 40 10) <| .seq (loadAt 11 10 25 3)
    (.seq add (.op (.alu .wordAdd 3 ![3,25])))

def forms : Prog :=
  .seq (.op (.const 3 (.word 0))) <| .seq (.op (.const 15 (.rational 0))) <|
  .seq (.op (.const 16 (.rational 0))) <| .seq (.op (.const 18 (.rational 0)))
    (.loop (belowLength 3 27) terms)

structure Partial (s : X) (v : Fin d → ℚ) (E P : Matrix (Fin d) (Fin d) ℚ)
    (c : Fin d) (i : ℕ) (t : X) : Prop where
  keep : High s t
  mem : t.mem = s.mem
  idx : t.regs 3 = .inl i
  mass : t.regs 15 = .inr (total (fun j => v j * (P j c)^2) i)
  energy : t.regs 16 = .inr (total (fun j => P j c * (E*P) j c) i)
  norm : t.regs 18 = .inr (peak (P.col c) i)

theorem terms_spec (h : Inputs s w p q r J v E P) (idx : s.regs 42 = .inl c.val)
    (g : Partial s v E P c i a) (hi : i < d) :
    ∃ t, Exec w terms a t 19 ∧ Partial s v E P c (i+1) t := by
  let j : Fin d := ⟨i,hi⟩
  have l := h.keep g.keep g.mem
  obtain ⟨x,run,val,off,fr⟩ := fetch_spec (c := c) (ptr := 38) (col := 42) j h.hd h.hd
    l.cols g.idx ((g.keep _ (by decide)).trans idx) l.ptr l.proj (by decide)
  have fit := h.ep.fit
  have lt : j.val*d+c.val < d*d := by rw [add_comm,mul_comm j.val]; exact offset_lt j c
  have cost := exec_loadFieldAt (dst := 9) (tmp := 11) (w := w) (x := (E*P) j c)
    ((fr.reg 40 (by decide)).trans l.cost) off (by omega) (by
      rw [fr.mem_eq,← Nat.add_assoc]; exact atCell l.ep j c)
  have room := h.wt.fit
  let y := (x.set 11 (.inl (r+(j.val*d+c.val)))).set 9 (.inr ((E*P) j c))
  have wt := exec_loadFieldAt (s := y) (base := 25) (index := 3) (dst := 11) (tmp := 10) (w := w) (a := 1) (i := i)
    (x := v j) (by exact (fr.reg 25 (by decide)).trans l.one)
    (by exact (fr.reg 3 (by decide)).trans g.idx) (by omega)
    (by exact (congrFun fr.mem_eq _).trans (l.wt.cell j))
  let z := (y.set 10 (.inl (1+i))).set 11 (.inr (v j))
  obtain ⟨t,sum,f,e,m⟩ := add_spec (s := z) (y := (E*P) j c) (z := v j)
    (x := P j c) (f := total (fun j => v j * (P j c)^2) i)
    (g := total (fun j => P j c * (E*P) j c) i) (h := peak (P.col c) i) w (by exact val) rfl rfl (by exact (fr.reg 15 (by decide)).trans g.mass)
    (by exact (fr.reg 16 (by decide)).trans g.energy) (by exact (fr.reg 18 (by decide)).trans g.norm)
  have ff := Frame.scratch sum.within {8,9,10,15,16,18} (by decide)
  have inc := exec_wordAdd (w := w) (dst := 3) (a := 3) (b := 25) (u := i) (v := 1)
    ((ff.reg 3 (by decide)).trans (by exact (fr.reg 3 (by decide)).trans g.idx))
    ((ff.reg 25 (by decide)).trans (by exact (fr.reg 25 (by decide)).trans l.one)) (lt_of_le_of_lt hi h.hd)
  have step : Exec w terms a (t.set 3 (.inl (i+1))) 19 := run.seq (cost.seq (wt.seq (sum.seq inc)))
  have fv := Frame.scratch step.within {3,8,9,10,11,15,16,18} (by decide)
  refine ⟨_,step,fun b hb => (fv.reg b (by simp; omega)).trans (g.keep _ hb),
    fv.mem_eq.trans g.mem,rfl,?_,?_,?_⟩
  · rw [total_step _ j]; exact f
  · rw [total_step _ j]; exact e
  · rw [peak_step _ j]; exact m

def formsCost (d : ℕ) := 4+(d*(19+2)+2)

theorem forms_spec (h : Inputs s w p q r J v E P) (idx : s.regs 42 = .inl c.val) :
    ∃ t, Exec w forms s t (formsCost d) ∧
      t.regs 15 = .inr (weight v (P.col c)) ∧
      t.regs 16 = .inr (P.col c ⬝ᵥ (E *ᵥ P.col c)) ∧
      t.regs 18 = .inr (maxAbs (P.col c)) ∧ High s t ∧ t.mem = s.mem := by
  let x := (((s.set 3 (.inl 0)).set 15 (.inr 0)).set 16 (.inr 0)).set 18 (.inr 0)
  have init : Partial s v E P c 0 x := by
    refine ⟨fun b hb => ?_,rfl,rfl,?_,?_,?_⟩
    · simp [x,Data.set,show b ≠ 3 by omega,show b ≠ 15 by omega,
        show b ≠ 16 by omega,show b ≠ 18 by omega]
    all_goals simp [x,Data.set]
  obtain ⟨t,run,g⟩ := scanExact 3 27 h.hd (Partial s v E P c)
    (fun _ _ z => ⟨z.idx,(z.keep _ (by decide)).trans h.cols⟩) init
    (fun _ _ z hi => terms_spec h idx z hi)
  rw [formsCost,show 4 = 1+(1+(1+1)) by decide]
  simp only [Nat.add_assoc]
  refine ⟨_,(exec_word (Nat.two_pow_pos w)).seq <| exec_zero.seq <| exec_zero.seq <|
    exec_zero.seq run,?_,?_,?_,g.keep,g.mem⟩
  · rw [g.mass,total_end]; rfl
  · rw [g.energy,total_end]; rfl
  · rw [g.norm,peak_end]

end
end MatrixDiscrepancy.RationalProjector.RowSelect.RAM.Columns

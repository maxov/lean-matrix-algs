import GraphAlgorithms.Balance

/-! The score of a nontrivial cut on Frontier's exact-real RAM. The input is the same
edge list and membership vector as for capacity. Every field in the output is computed. -/
namespace GraphAlgorithms.Cut
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Scan
noncomputable section
open MatrixAlgorithms (D Block initial)
variable {n m : ℕ} {G : Graph n m} {S : Finset (Fin n)}

def normalize : Block :=
  .seq (.op (.alu .toField 8 ![1])) <| .seq (.op (.alu .sub 8 ![8,7])) <|
  takeMin 7 8

def finish : Block := .seq normalize (.op (.alu .div 9 ![4,7]))

structure Balanced (G : Graph n m) (S : Finset (Fin n)) (d : D) : Prop where
  zero : d.regs 0 = .inl 0
  one : d.regs 3 = .inl 1
  cap : d.regs 4 = .inr (capacity G S)
  bal : d.regs 7 = .inr (balance S)

structure Answer (a : Instance) (d : D) : Prop extends Balanced a.graph a.side d where
  ratio : d.regs 9 = .inr (expansion a.graph a.side)

theorem normalize_spec {w : ℕ} {d : D} (h : CountInv G S n d)
    (fit : n < 2^w) : ∃ t, Exec w normalize d t 4 ∧ Balanced G S t ∧ t.mem = d.mem := by
  have cast : Exec (M := real) w (.op (.alu .toField 8 ![1])) d (d.set 8 (.inr n)) 1 := by
    apply Cslib.Program.Exec.op
    change (Op.alu (M := real) .toField 8 ![1]).eval w d = _
    simp [Op.eval, real, model, evalOp, admissible, Data.put, h.len, fit]
  have card : d.regs 7 = .inr (S.card : ℝ) := by rw [h.acc, total_eq]
  let v := (d.set 8 (.inr n)).set 8 (.inr ((n : ℝ) - S.card))
  have diff := exec_sub (s := d.set 8 (.inr n)) (w := w) (dst := 8) (a := 8) (b := 7)
    (x := (n : ℝ)) (y := (S.card : ℝ)) rfl (by exact card)
  obtain ⟨e, branch, bal, keep⟩ := takeMin_spec (s := v) (a := 7) (b := 8) (x := (S.card : ℝ))
    (y := (n : ℝ) - S.card) w (by exact card) rfl
  have hb : e.regs 7 = .inr (balance S) := by
    rw [balance, Nat.cast_min, Nat.cast_sub (show S.card ≤ n by simpa using S.card_le_univ)]
    exact bal
  have hc : e.regs 4 = .inr (capacity G S) := (keep.reg 4 (by decide)).trans h.cap
  exact ⟨_,cast.seq (diff.seq branch),
    ⟨(keep.reg 0 (by decide)).trans h.zero,(keep.reg 3 (by decide)).trans h.one,hc,hb⟩,keep.mem_eq⟩

theorem finish_spec {w : ℕ} {d : D} {a : Instance} (h : CountInv a.graph a.side a.n d)
    (fit : a.n < 2^w) : ∃ t, Exec w finish d t 5 ∧ Answer a t ∧ t.mem = d.mem := by
  obtain ⟨e,run,g,mem⟩ := normalize_spec h fit
  have positive : 0 < (balance a.side : ℝ) := Nat.cast_pos.mpr ((balance_pos _).mpr a.valid)
  have divide := exec_div (w := w) (dst := 9) g.cap g.bal positive.ne'
  exact ⟨_,run.seq divide,⟨⟨g.zero,g.one,g.cap,g.bal⟩,rfl⟩,mem⟩

def outputEnc : ValueEncoding real Score :=
  (encProd encReal (encProd encReal encReal)).comap
    (fun z => (z.boundary, (z.size : ℝ), z.ratio)) (by
      rintro ⟨x,i,q⟩ ⟨y,j,r⟩ h
      simp only [Prod.mk.injEq, Nat.cast_inj] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl)

instance : RealEncodable Score := ⟨outputEnc⟩

def write : Block :=
  .seq (.op (.store 0 4)) <| .seq (.op (.store 3 7)) <|
  .seq (.op (.alu .wordAdd 10 ![3,3])) (.op (.store 10 9))

theorem write_spec {a : Instance} {w : ℕ} {d : D} (h : Answer a d) (fit : 2 < 2^w) :
    ∃ t, Exec w write d t 4 ∧ slice 0 outputEnc w (score a.graph a.side) t ∧
      Frame Set.univ {0,1,2} d t := by
  have first := Exec.store (k := w) (x := d) (addr := 0) (src := 4) (a := 0)
    (by simp [real, model, address, h.zero]) (by simp [real, model, admissible, h.cap])
  let e := d.write 0 (d.regs 4)
  have second := Exec.store (k := w) (x := e) (addr := 3) (src := 7) (a := 1)
    (by simp [real, model, address, e, Data.write, h.one, show 1 < 2^w by omega])
    (by simp [real, model, admissible, e, Data.write, h.bal])
  let f := e.write 1 (e.regs 7)
  have plus := exec_wordAdd (x := f) (dst := 10) (a := 3) (b := 3) (u := 1) (v := 1)
    (by exact h.one) (by exact h.one) fit
  have last := Exec.store (k := w) (x := f.set 10 (.inl 2)) (addr := 10) (src := 9) (a := 2)
    (by simp [real, model, address, Data.set, fit])
    (by simp [real, model, admissible, Data.set, Function.update, f, e, Data.write, h.ratio])
  refine ⟨_, first.seq (second.seq (plus.seq last)),
    ⟨0, h.zero, Nat.two_pow_pos _, ?_, ?_, ?_⟩, ⟨by simp, ?_⟩⟩
  · change 0 + 3 ≤ 2^w
    omega
  · simp [outputEnc, score, Data.set, Function.update, Data.write, f, e, h.cap, h.bal, h.ratio]
    simp [OutputsSlice]
  · simp [outputEnc, admissible]
  · intro j hj
    simp at hj
    simp [Data.set, Data.write, f, e, hj]

def scoreProgram : Block := .seq tally (.seq finish write)

def evaluateScore (a : Instance) := score a.graph a.side

def scoreEntry : Rep real 24 Instance := fun w a s => Energy.entry w (input a) s

/-- Only the first three memory cells may change. -/
theorem score_spec : Realizes scoreProgram scoreEntry (slice 0 outputEnc) evaluateScore
    (fun a => 17*a.m + 6*a.n + 24) (Frame Set.univ {0,1,2}) := by
  intro w a s hs
  have wide : 6 ≤ w := hs.1
  have room : (2:ℕ)^6 ≤ 2^w := Nat.pow_le_pow_right (by decide) wide
  have fit := hs.2.1
  rw [EnergyInput.size] at fit
  change a.m*3+1+(a.n+1) ≤ 2^w at fit
  obtain ⟨d,run,h⟩ := tally_spec a.graph a.side hs
  obtain ⟨e,hf,ans,mem⟩ := finish_spec (a := a) h (by omega : a.n < 2^w)
  obtain ⟨t,hw,out,frame⟩ := write_spec ans (by omega : 2 < 2^w)
  refine ⟨t,run.seq (hf.seq hw).within,out,⟨by simp,?_⟩⟩
  intro j hj
  have same := Frame.of_no_store run (by
    simp [tally, Energy.setup, Energy.body, Energy.readVertex, loadAt, initCount, countStep])
  rw [frame.mem j hj, mem, same.mem_eq]

theorem score_run (a : Instance) (w : ℕ) (wide : 6 ≤ w) (fit : InputFits w (input a).cells) :
    ∃ t, ExecutesSlice (M := real) w (scoreProgram.program 0) (.initList (.inl 0) (input a).cells)
      (outputEnc.encode (evaluateScore a)) t ∧ t ≤ 17*a.m + 6*a.n + 25 := by
  have pc : scoreProgram.size < 2^w :=
    lt_of_lt_of_le (by decide : scoreProgram.size < 2^6)
      (Nat.pow_le_pow_right (by decide) wide)
  exact score_spec.executesSlice (a := a) (s := initial (input a).cells) (Energy.entry_init _ wide fit) pc

def scoreSize (a : Instance) := a.m + a.n

/-- The same program computes capacity, balance and expansion for every proper cut. -/
theorem score_work : RealComputableInO evaluateScore (· + 1) scoreSize := by
  apply score_spec.work (k := 6) (c := 25) (by decide) (by decide) (by decide)
  · exact fun a _ hw => Energy.entry_init (input a) ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hw)
  · intro a; unfold scoreSize; omega

end
end GraphAlgorithms.Cut

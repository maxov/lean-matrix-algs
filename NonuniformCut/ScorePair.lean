import NonuniformCut.ScoreKernel

/-! Fetch the two scores by quotient and remainder. Capacity and demand
entries have the same flat index, so they need no further conversion. -/
namespace SC.Scores
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic MatrixAlgorithms.Dense
variable {n w p q r : ℕ} {C D : Fin n → Fin n → ℚ} {f : Fin n → ℚ} {s d : State} {t : ℚ}

structure ArrayAt {l : ℕ} (s : State) (w p : ℕ) (v : Fin l → ℚ) : Prop where
  fit : p+l < 2^w
  cell : ∀ i : Fin l, s.mem (p+i.val) = .inr (v i)

theorem ArrayAt.keep (h : ArrayAt s w p f) (mem : d.mem = s.mem) : ArrayAt d w p f :=
  ⟨h.fit, fun i => by rw [mem,h.cell]⟩

structure Weights (s : State) (w p q : ℕ) (C D : Fin n → Fin n → ℚ) : Prop where
  one : s.regs 1 = .inl 1
  size : s.regs 2 = .inl n
  cap : s.regs 5 = .inl p
  dem : s.regs 6 = .inl q
  len : s.regs 7 = .inl (n*n)
  cs : ArrayAt s w p (flat (Matrix.of C))
  ds : ArrayAt s w q (flat (Matrix.of D))

structure Row (s : State) (w p q r : ℕ) (C D : Fin n → Fin n → ℚ) (f : Fin n → ℚ)
    : Prop extends Weights s w p q C D where
  ptr : s.regs 4 = .inl r
  data : ArrayAt s w r f

def readPair : Block :=
  .seq (.op (.alu .wordDiv 11 ![10,2])) <| .seq (.op (.alu .wordMod 12 ![10,2])) <|
  .seq (loadAt 11 11 4 11) (loadAt 12 12 4 12)

def pair : Block := .seq readPair crossing

theorem pair_spec (i : Fin (n*n)) {a b : ℚ} (h : Row s w p q r C D f)
    (idx : s.regs 10 = .inl i.val) (th : s.regs 13 = .inr t)
    (c : s.regs 14 = .inr a) (e : s.regs 15 = .inr b) :
    ∃ d, ExecWithin w pair s d 15 ∧
      d.regs 14 = .inr (a + contribution (f i.divNat) (f i.modNat) t (C i.divNat i.modNat)) ∧
      d.regs 15 = .inr (b + contribution (f i.divNat) (f i.modNat) t (D i.divNat i.modNat)) := by
  have A := h.cs.fit
  have B := h.ds.fit
  have F := h.data.fit
  have x := i.divNat.isLt
  have y := i.modNat.isLt
  have fit : i.val < 2^w := by omega
  have pos : 0 < n := by omega
  let u := (((s.set 11 (.inl i.divNat.val)).set 12 (.inl i.modNat.val)).set 11
    (.inl (r+i.divNat.val))).set 11 (.inr (f i.divNat))
  let v := (u.set 12 (.inl (r+i.modNat.val))).set 12 (.inr (f i.modNat))
  have read : Exec w readPair s v 6 :=
    thenDo 5 (exec_wordDiv idx h.size fit (by omega) pos) <|
    thenDo 4 (exec_wordMod (by exact idx) (by exact h.size) fit (by omega) pos) <|
    thenDo 2 (exec_loadFieldAt (by exact h.ptr) (i := i.divNat.val) rfl (by omega)
      (h.data.cell i.divNat))
      (exec_loadFieldAt (by exact h.ptr) (i := i.modNat.val) rfl (by omega)
        (h.data.cell i.modNat))
  have add : ∃ d, Exec w addPair v d 6 ∧ d.regs 14 = .inr (a+C i.divNat i.modNat) ∧
      d.regs 15 = .inr (b+D i.divNat i.modNat) := by
    refine ⟨_,thenDo 4 (exec_loadFieldAt (by exact h.cap) (by exact idx) (by omega)
      (h.cs.cell i)) <| thenDo 3 (exec_add (by exact c) rfl) <|
      thenDo 1 (exec_loadFieldAt (by exact h.dem) (by exact idx) (by omega)
        (h.ds.cell i)) (exec_add (by exact e) rfl),rfl,rfl⟩
  obtain ⟨d,run,hc,hd⟩ := crossing_spec (s := v) (x := f i.divNat) (y := f i.modNat)
    th rfl rfl c e add
  exact ⟨d,read.within.seq run,hc,hd⟩

end SC.Scores

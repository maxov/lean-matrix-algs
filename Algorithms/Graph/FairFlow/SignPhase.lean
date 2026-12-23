import Algorithms.Graph.FairFlow.Compiler

/-! Sampling before the scale-dependent hierarchy code. The scale
word is read from the encoded graph after the sign table is complete. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network
open RAMLib RAMLib.Registers RAMLib.Online RAMLib.Online.Flat Cslib MatrixAlgorithms
variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]
    {G : Network V E} {w H U T pc : ℕ} {wide : 2^1 < 2^w}
    {prog : Program 25} {score : Score (Exit 25)} {xs : Cells} {a : D}
local notation "N" => Fintype.card V
local notation "M" => Fintype.card E
local notation "B" => G.autoBits
local notation "Q" => G.tableStart
local notation "R" => approximatorRate (B)

def signPhase (pre : MatrixAlgorithms.Block) : Flat.Block 25 :=
  .seq (Buffer.after (rename (localReg 1) (.seq pre prepareSigns)) (signSlots.trans (localReg 1)))
    (.cpu (.op (.load 24 14)))

def WithScale (G : Network V E) (before : ℕ → ℕ ⊕ ℝ) (z : Data 25) :=
  G.RawOutput (Fintype.equivFin V) (approximatorRate G.autoBits)
    (.inl (signCount G.autoBits (Fintype.card V)),view (localReg 1) z) before

theorem WithScale.keep {z y : Data 25} {before : ℕ → ℕ ⊕ ℝ} (h : G.WithScale before z)
    (mem : y.mem = z.mem) (regs : ∀ i, i ≠ 23 → i ≠ 24 → y.regs i = z.regs i) :
    G.WithScale before y := by
  obtain ⟨_,out,rest,ptr,t,cert,data⟩ := h
  refine ⟨rfl,?_,fun j hj => (congrFun mem _).trans (rest j hj),
    ⟨(regs 14 (by decide) (by decide)).trans ptr.graph,
      (regs 2 (by decide) (by decide)).trans ptr.signs,
      (regs 1 (by decide) (by decide)).trans ptr.size,
      (regs 3 (by decide) (by decide)).trans ptr.one⟩,t,cert,?_⟩
  · change GenericRAM.OutputsSlice y.mem _ _
    rw [mem]
    exact out
  exact fun i j r v => (congrFun mem _).trans (data i j r v)

theorem WithScale.build {z : Data 25} {before : ℕ → ℕ ⊕ ℝ} (h : G.WithScale before z)
    (room : G.approximatorLimit < 2^w) :
    ∃ u, GenericRAM.ExecWithin w (finishUsing G.approximatorCode) z u
        (finishCost N (Fintype.card ↥(live G.cap)) B R) ∧
      G.ApproxOutput (u.regs 6,u) ∧ ∀ j, G.reserved ≤ j → u.mem j = before j := by
  obtain ⟨u,go,base,tape,out⟩ := RawOutput.approximatorUsing (s := z) h rfl (G.approximator_rows room)
    forest_limit room
  refine ⟨_,go,out.output base,?_⟩
  intro j hj
  unfold reserved at hj
  exact (out.keep j (by omega) (.inr (by omega))).trans (h.2.2.1 j (by omega))

theorem signPhase_spec {pre : MatrixAlgorithms.Block} {δ : ℝ}
    (run : GenericRAM.ExecWithin w pre (MatrixAlgorithms.initial xs) a U)
    (zero : a.regs 0 = .inl 0) (cells : GenericRAM.OutputsSlice a.mem 0 G.rawCells)
    (width : inputWidth B N M ≤ w)
    (place : Placed (signSource w wide) prog pc (signPhase pre))
    (timed : score.deadline = true) (nn : 0 ≤ δ)
    (done : ∀ z, G.WithScale a.mem z → z.regs 24 = .inl B →
      Bound (step (signSource w wide) prog) score (pc+(signPhase pre).size,z) H T δ) :
    Bound (step (signSource w wide) prog) score (pc,start25 xs) H
      (U+inputTime B N M+T) (1/2^B+δ) := by
  let src := signSource w wide
  let count := signCount B N
  obtain ⟨_,_,d,init,ready,data⟩ := G.prepare_from src a zero cells width
  obtain ⟨u,go,eq,_⟩ := invokeWithin (x := start25 xs) (Nat.le_add_right 24 1) (run.seq init)
  change view (localReg 1) u = d at eq
  subst d
  have free (i j : ℕ) : score.pay i j = 0 := by
    simp [Score.pay,(score.limited timed).1,(score.limited timed).2.1]
  let L := signLayout B (Fintype.equivFin V)
  let f := fun t => Random.miss (G.Certificate R t) + δ
  have fill := Buffer.fill_spec (v := score) (H := H) (T := 1+T) L ready.lift place.left.right f (by
    intro t z hz
    by_cases ok : G.Certificate R (L t)
    case neg =>
      apply (Bound.late timed).mono le_rfl le_rfl
      unfold f Random.miss
      split
      · contradiction
      exact le_add_of_nonneg_right nn
    have raw : G.WithScale a.mem z := data.output (wide := wide) (Fintype.equivFin V) _
      (.inl count,view (localReg 1) z) ⟨rfl,by simpa [src,signSource,L] using hz.restrict⟩ ok
    have ptr : z.regs 14 = .inl (COO.height M-1) := raw.2.2.2.1.graph
    have stored : z.mem (COO.height M-1) = .inl B := by
      have arr := raw.2.1
      rw [preparedCells_eq] at arr
      exact (GenericRAM.outputsSlice_cons.mp arr).1
    have small : B < 2^w := by
      have := (input_space (b := B) (n := N) (m := M)
        (Fintype.card_le_of_injective _ (Subtype.val_injective (p := (· ∈ live G.cap))))
        (by simpa [WordRAM.Fits] using G.normalized_input.sign_fit)).2.1
      exact (Nat.lt_of_succ_lt this).trans_le (Nat.pow_le_pow_right (by decide) width)
    have low : COO.height M-1 < 2^w := by
      have top : G.tableStart+count < 2^w := ready.room
      unfold tableStart signBase COO.width at top
      omega
    let y := z.set 24 (.inl B)
    have read := RAMLib.Algebraic.exec_read (dst := 24) ptr stored low (decide_eq_true small)
    have post : G.WithScale a.mem y := raw.keep rfl (fun i _ h => by simp [y,GenericRAM.Data.set,h])
    have last := Bound.cpu place.right read.within (done y post rfl)
    rw [free,zero_add] at last
    unfold f Random.miss
    split
    case isFalse => contradiction
    rw [zero_add]
    simpa only [src,signPhase,Buffer.after,Flat.Block.size,Nat.add_assoc] using last)
  have all := Bound.cpu place.left.left go fill
  rw [free,free,zero_add,zero_add] at all
  apply all.mono le_rfl
  · change U+(71*M+4*B+117)+(15*count+2+(1+T)) ≤ U+((71*M+4*B+117)+(15*count+3))+T
    omega
  unfold f
  rw [Random.mean_add,Random.mean_const]
  exact add_le_add (G.sampled_certificate R) le_rfl

end GraphAlgorithms.Congestion.Network

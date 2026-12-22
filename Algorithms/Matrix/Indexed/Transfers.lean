import Algorithms.Matrix.Indexed.Move

/-! Fold a sequence of transfers in reverse order, charging one record read and three indexed updates per transfer. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Transfers
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {w p q r : ℕ} {s t : D} {d : V → ℝ} {f : E → ℝ} {c : ℝ}

def cells (xs : List (Move V E)) := xs.reverse.flatMap Move.cells

def result (c : ℝ) (f : E → ℝ) (d : V → ℝ) (xs : List (Move V E)) :=
  xs.foldr (fun a z => a.apply c z.1 z.2) (f,d)

def batch : Block := Record.collect 7 1 12 [8,9,10,11] step

variable {xs : List (Move V E)}

omit [DecidableEq V] [DecidableEq E] in
theorem cells_length (xs : List (Move V E)) : (cells xs).length = xs.length*4 := by
  rw [cells,Record.cells_length _ (n := 4) (fun _ => rfl),List.length_reverse]

omit [DecidableEq V] [DecidableEq E] in
theorem valid (hv : Fintype.card V < 2^w) (he : Fintype.card E < 2^w) (x : Move V E) :
    Record.Valid w x.cells := by
  have hs : loc x.src < 2^w := ((Fintype.equivFin V x.src).isLt.trans hv)
  have hd : loc x.dst < 2^w := ((Fintype.equivFin V x.dst).isLt.trans hv)
  have hk : loc x.key < 2^w := ((Fintype.equivFin E x.key).isLt.trans he)
  simp [Record.Valid,Move.cells,admissible,hs,hd,hk]

theorem batch_spec (lo : p+Fintype.card V ≤ q) (mid : q+Fintype.card E < r)
    (fit : r+(cells xs).length < 2^w) (balances : s.regs 5 = .inl p)
    (output : s.regs 6 = .inl q) (rate : s.regs 15 = .inr c)
    (atPtr : s.regs 7 = .inl r) (inc : s.regs 1 = .inl 1)
    (stop : s.regs 12 = .inl (r+(cells xs).length))
    (input : OutputsSlice s.mem r (cells xs)) (x : At s p d) (y : At s q f) :
    ∃ t, ExecWithin w batch s t (xs.length*24+2) ∧ At t p (result c f d xs).2 ∧
      At t q (result c f d xs).1 ∧ ∀ j, j < p ∨ q+Fintype.card E ≤ j → t.mem j = s.mem j := by
  let I (ys : List (Move V E)) (t : D) :=
    At t p (result c f d ys).2 ∧ At t q (result c f d ys).1 ∧
    t.regs 5 = .inl p ∧ t.regs 6 = .inl q ∧ t.regs 15 = .inr c
  obtain ⟨t,run,⟨v,u,_⟩,_,fr⟩ := Record.collect_spec (xs := xs) (enc := Move.cells)
    (is := [8,9,10,11]) (R := work) (W := Set.Ico p (q+Fintype.card E)) (body := step)
    (b := 14) I (fun _ => rfl) (by decide)
    (valid (by omega : Fintype.card V < 2^w) (by omega)) (by decide)
    (by intro i hi; simp [work] at hi ⊢; tauto) (by unfold work; decide)
    (fun _ h => h.2.trans mid)
    (by
      rintro ys u v ⟨x,y,p,q,c⟩ e
      exact ⟨Column.keep x (fun _ => congrFun e.mem_eq _),Column.keep y (fun _ => congrFun e.mem_eq _),
        (e.reg 5 (by decide)).trans p,(e.reg 6 (by decide)).trans q,(e.reg 15 (by decide)).trans c⟩)
    (by
      rintro a ys u _ ⟨x,y,v,b,k⟩ _ vals
      obtain ⟨t,run,out,done,fr⟩ := step_spec a lo (by omega : q+Fintype.card E < 2^w) v b k vals x y
      exact ⟨t,run.within,⟨out,done,(fr.reg 5 (by unfold work; decide)).trans v,(fr.reg 6 (by unfold work; decide)).trans b,
        (fr.reg 15 (by unfold work; decide)).trans k⟩,fr⟩)
    ⟨x,y,balances,output,rate⟩ atPtr inc stop fit input
  exact ⟨t,run,v,u,fun j hj => fr.mem j (by simp; omega)⟩

end MatrixAlgorithms.Indexed.Transfers

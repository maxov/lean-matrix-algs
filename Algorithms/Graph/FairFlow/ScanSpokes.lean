import Algorithms.Graph.FairFlow.EmitSpoke

/-! One pass over a spoke column. The output cursor advances only
for a nonzero entry at a retained vertex. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Regional
open MatrixAlgorithms MatrixAlgorithms.Indexed Kernel RAMLib RAMLib.Algebraic Finset Traversal
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V E : Type} [Fintype V] [DecidableEq V] {G : Network V E}
    {w p q a m : ℕ} {s : D} {U : Finset V}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V
variable {A : Finset V} {c : Option Bool → V → ℝ} {j z : ℕ} {i : Option Bool}
local notation "n" => Fintype.card (Subtype (· ∈ A))

theorem SpokeInput.keep {t : D} (h : SpokeInput A U q j s)
    (reg : ∀ i : Reg, i ∈ ([1,5,7,9,11,12] : List Reg) → t.regs i = s.regs i)
    (low : q+N ≤ p) (keys : j+A.card ≤ p) (mem : ∀ k < p, t.mem k = s.mem k) :
    SpokeInput A U q j t := by
  refine ⟨h.toMapping.keep ?_ (fun _ _ hi => mem _ (by omega)),
    (reg 7 (by decide)).trans h.len,(reg 9 (by decide)).trans h.src,
    Algebraic.Record.keepSlice h.data ?_⟩
  · intro r hr
    exact reg r (by simp at hr ⊢; tauto)
  intro k _ hi
  rw [vertices_length] at hi
  exact mem k (by omega)

def scanSpokes : Block := .loop (belowLength 3 7) emitSpoke

theorem SpokeInput.scan (h : SpokeInput A U q j s) (sub : U ⊆ A) {f : V → ℝ}
    (row : s.regs 2 = .inl (U.card+(hubIndex i).val)) (cur : s.regs 3 = .inl 0)
    (ptr : s.regs 4 = .inl p) (base : s.regs 10 = .inl z)
    (data : OutputsSlice s.mem z (Traversal.column A f)) (eq : ∀ v ∈ U, f v = c i v)
    (fit : N+2 < 2^w) (low : q+N ≤ p) (keys : j+A.card ≤ p) (weights : z+A.card ≤ p)
    (room : p+(spokeCells U c i).length < 2^w) :
    ∃ t, ExecWithin w scanSpokes s t (A.card*18+2) ∧
      t.regs 4 = .inl (p+(spokeCells U c i).length) ∧ OutputsSlice t.mem p (spokeCells U c i) ∧
      Outside s t p (spokeCells U c i).length := by
  let I (k : ℕ) (d : D) := SpokeInput A U q j d ∧ d.regs 3 = .inl k ∧
    d.regs 2 = .inl (U.card+(hubIndex i).val) ∧ d.regs 10 = .inl z ∧
    OutputsSlice d.mem z (Traversal.column A f)
  have len := Fintype.card_coe A
  have start : I 0 s := ⟨h,cur,row,base,data⟩
  rw [← spoke_records sub i eq] at room ⊢
  obtain ⟨t,run,_,last,out,fr⟩ := Algebraic.Record.appendScan_spec
    (b := 16) (idx := 3) (len := 7) (ptr := 4) (body := emitSpoke)
    (fun r : Fin n => liveSpoke U i f (regionOrder A r)) (by omega : n < 2^w) I
    (fun _ _ hd => ⟨hd.2.1,by rw [len]; exact hd.1.len⟩) start ptr (by
      rintro r d k ⟨hd,atR,src,dst,vals⟩ pos le bound
      obtain ⟨e,go,next,last,chunk,fr⟩ := hd.emit r src atR pos dst vals fit
        (by omega) (by omega) (by omega) (bound.trans_lt room)
      refine ⟨e,go,⟨hd.keep (Frame.savedList go _ rfl) low keys (fun _ hi => fr _ (by omega)),
        next,(Frame.saved go 2 rfl).trans src,(Frame.saved go 10 rfl).trans dst,
        Algebraic.Record.keepSlice vals ?_⟩,last,chunk,fr⟩
      intro x _ hi
      rw [column_length] at hi
      exact fr x (by omega))
  rw [len] at run
  exact ⟨t,run,last,out,fr⟩

end GraphAlgorithms.Congestion.Network.Regional

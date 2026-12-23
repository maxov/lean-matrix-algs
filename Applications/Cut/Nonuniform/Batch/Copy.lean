import Applications.Cut.Nonuniform.Batch.Move

/-! Relocate the two weight matrices and the tape together with their
length headers. The exact copy cost includes both tagged loads and stores. -/
namespace SC.BatchRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.TrialRAM (X Prog bank view lift high low)
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat flat_apply)

variable {n w p q i j t : ℕ} {s b c : X} {a : Input}

def slots : Tabulate 48 := ⟨13,10,1,42,14,15,by decide,by decide⟩

def protect : Prog := .seq locate (slots.copy 11)

def copyCost (a : Input) := 10+(1+(count a*7+2))

def Valid (w : ℕ) (a : Input) := ∀ v ∈ cells a, admissible w v = true

structure Prepared (s : X) (w : ℕ) (a : Input) : Prop where
  header : GramRAM.Header (view s) a.n 0
  data : GramRAM.TableAt (view s) w a.A
  ptr : s.regs 8 = .inl (ceiling a)
  count : s.regs 9 = .inl 0

theorem protect_spec (h : Prepared s w a) (fit : Fits w a) (ok : Valid w a)
    (payload : OutputsSlice s.mem (GramRAM.column a.n) (.inl (count a) :: cells a)) :
    ∃ b, Exec w protect s b (copyCost a) ∧ Locations b a ∧ Prepared b w a ∧
      OutputsSlice b.mem (destination a) (cells a) := by
  rw [outputsSlice_cons] at payload
  obtain ⟨c,prep,hc,len,src,f⟩ := locate_spec h.header h.ptr payload.1 fit
  have size := fit.pre
  have le := column_le a
  let P (i : Fin 48) := i < 13 ∨ 28 ≤ i
  have one : c.regs 1 = .inl 1 := (f.reg 1 (by decide)).trans h.header.one
  obtain ⟨b,run,_,out,k,mem⟩ := slots.copy_spec P (z := (cells a).get)
    (fun i hi => by change i ≠ 13 ∧ i ≠ 15 ∧ i ≠ 14; unfold P at hi; omega)
    (by decide) (by decide) (by decide) one len hc.base src
    (by unfold count at size; omega) fit.pre.le (by unfold count at size; omega)
    (Or.inl (by unfold destination count; omega))
    (fun j => (congrFun f.mem_eq _).trans (payload.2 j.val j.isLt)) (fun _ => ok _ (List.get_mem ..))
  have lowRegs (i : Fin 48) (hi : i < 10) : b.regs i = s.regs i :=
    (k i (Or.inl (by omega))).trans (f.reg i (by simp; omega))
  refine ⟨b,prep.seq run,hc.keep (fun i hi => k i (Or.inr hi)),
    ⟨h.header.keep (fun i hi => lowRegs (bank i) (by change i.val < 10; omega)),
      ⟨h.data.fit,?_⟩,(lowRegs 8 (by decide)).trans h.ptr,(lowRegs 9 (by decide)).trans h.count⟩,
      fun i hi => out ⟨i,hi⟩⟩
  intro j
  have before : 3+j.val < destination a := by unfold destination; unfold GramRAM.column at le; omega
  exact (mem _ (Or.inl before)).trans ((congrFun f.mem_eq _).trans (h.data.cell j))

end SC.BatchRAM

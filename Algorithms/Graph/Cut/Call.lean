import Algorithms.Graph.Cut.Score
import Algorithms.Matrix.Core.Copy

/-! The reusable evaluator also accepts empty and full sides. It
stores the capacity before using its register for guarded division. -/
namespace GraphAlgorithms.Cut
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open MatrixAlgorithms (D Block keepSlice)
open MatrixAlgorithms.Kernel (Outside)
noncomputable section
variable {n m p w : ℕ} {G : Graph n m} {S : Finset (Fin n)} {s : D}

def emit : Block :=
  .seq (.op (.store 11 4)) <| .seq (storeAt 7 10 11 3) <|
    .seq (checkedDiv 4 7 8) (storeAt 4 10 10 3)

theorem emit_spec (ans : Balanced G S s) (ptr : s.regs 11 = .inl p) (room : p+3 ≤ 2^w) :
    ∃ t, Exec w emit s t 9 ∧ slice 11 outputEnc w (score G S) t ∧ Outside s t p 3 := by
  have cap := Exec.store (k := w) (x := s) (addr := 11) (src := 4) (a := p)
    (by simp [real,model,address,ptr,show p < 2^w by omega])
    (by simp [real,model,admissible,ans.cap])
  rw [ans.cap] at cap
  let d := s.write p (.inr (capacity G S))
  have bal := exec_storeFieldAt (s := d) (base := 11) (index := 3) (src := 7) (tmp := 10)
    (a := p) (i := 1) (x := (balance S : ℝ)) ptr ans.one (by omega : p+1 < 2^w) (by decide) ans.bal
  let e := (d.set 10 (.inl (p+1))).write (p+1) (.inr (balance S))
  obtain ⟨f,div,ratio,_,keep⟩ := checkedDiv_spec (s := e) (a := 4) (b := 7) (flag := 8)
    (x := capacity G S) (y := (balance S : ℝ)) w ans.cap ans.bal (by decide) (by decide)
  have last := exec_storeFieldAt (tmp := 10) ((keep.reg 10 (by decide)).trans
    (show e.regs 10 = .inl (p+1) from rfl)) ((keep.reg 3 (by decide)).trans ans.one)
    (by omega : p+1+1 < 2^w) (by decide) ratio
  refine ⟨_,cap.seq (bal.seq (div.seq last)),⟨p,(keep.reg 11 (by decide)).trans ptr,
    by omega,room,?_,?_⟩,?_⟩
  · change OutputsSlice (V := ℕ ⊕ ℝ) _ p [.inr (capacity G S),.inr (balance S),.inr (expansion G S)]
    simp [outputsSlice_cons,Data.set,Data.write,keep.mem_eq,e,d,expansion,show p ≠ p+1+1 by omega]
    simp [OutputsSlice]
  · simp [outputEnc,admissible]
  · intro j hj
    simp [Data.write,Data.set,keep.mem_eq,e,d,show j ≠ p by omega,show j ≠ p+1 by omega,
      show j ≠ p+2 by omega]

def scoreAt : Block :=
  .seq (.seq (.op (.const 0 (.word 0))) (.op (.const 2 (.word 0)))) <|
    .seq (.seq tally normalize) emit

theorem scoreAt_spec (G : Graph n m) (S : Finset (Fin n)) (wide : 6 ≤ w)
    (stored : OutputsSlice s.mem 0 (membership G S).cells)
    (fit : (membership G S).cells.length ≤ 2^w)
    (ptr : s.regs 11 = .inl p) (room : p+3 ≤ 2^w) :
    ∃ t, ExecWithin w scoreAt s t (17*m+6*n+30) ∧
      slice 11 outputEnc w (score G S) t ∧ Outside s t p 3 := by
  have init := (exec_word (s := s) (dst := 0) (Nat.two_pow_pos w)).seq
    (exec_word (dst := 2) (Nat.two_pow_pos w))
  obtain ⟨d,run,h⟩ := tally_spec G S (s := (s.set 0 (.inl 0)).set 2 (.inl 0))
    ⟨wide,fit,rfl,rfl,stored⟩
  rw [EnergyInput.size] at fit
  simp only [membership] at fit
  obtain ⟨e,norm,ans,mem⟩ := normalize_spec h (by omega : n < 2^w)
  have saved : e.regs 11 = .inl p := (Frame.reg_of_untouched (run.seq norm.within) 11 (by
    simp [tally,Energy.setup,Energy.body,Energy.readVertex,loadAt,initCount,countStep,
      normalize,takeMin,replaceIf,Frame.destination])).trans ptr
  obtain ⟨t,save,out,rest⟩ := emit_spec ans saved room
  have same := Frame.of_no_store run (by
    simp [tally,Energy.setup,Energy.body,Energy.readVertex,loadAt,initCount,countStep])
  exact ⟨_,(init.within.seq ((run.seq norm.within).seq save.within)).mono (by omega),out,
    fun j hj => (rest j hj).trans (congrFun (mem.trans same.mem_eq) j)⟩

/-- A destination after the input keeps both the graph and indicator live. -/
theorem evaluate_keep (G : Graph n m) (S : Finset (Fin n)) (wide : 6 ≤ w)
    (stored : OutputsSlice s.mem 0 (membership G S).cells)
    (ptr : s.regs 11 = .inl p) (sep : (membership G S).cells.length ≤ p) (room : p+3 ≤ 2^w) :
    ∃ t, ExecWithin w scoreAt s t (17*m+6*n+30) ∧
      OutputsSlice t.mem 0 (membership G S).cells ∧ slice 11 outputEnc w (score G S) t ∧
      Outside s t p 3 := by
  obtain ⟨t,run,answer,rest⟩ := scoreAt_spec G S wide stored (by omega) ptr room
  exact ⟨_,run,keepSlice stored (fun j hj => rest _ (by omega)),answer,rest⟩

end
end GraphAlgorithms.Cut

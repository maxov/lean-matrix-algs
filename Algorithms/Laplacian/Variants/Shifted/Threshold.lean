import Algorithms.Laplacian.Factor.Storage.Output.Send
import Algorithms.Laplacian.Solve.Refinement.Residual
import Algorithms.Matrix.Elimination.Inverse

/-! Copy the threshold from the input into the first cell above the solver's
working memory. The packed factor overwrites the old threshold cell. -/
namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

open MatrixAlgorithms.SparseFactor MatrixAlgorithms.Operator
variable {w n z f B p : ℕ} {s t : D} {l : List (Edit n)} {d : Vec n}

open Refinement (thresholdAt)
variable {τ : ℝ}

def storeTarget : Block :=
  .seq (.op (.alu .wordAdd 4 ![4,1])) <|
  .seq (.op (.alu .wordAdd 4 ![4,14])) <|
  .seq (.op (.alu .wordAdd 4 ![4,14])) <|
  .seq (.op (.alu .wordAdd 4 ![4,14])) (.op (.store 4 15))

theorem storeTarget_spec (one : s.regs 1 = .inl 1) (dst : s.regs 4 = .inl p)
    (dim : s.regs 14 = .inl n) (target : s.regs 15 = .inr τ) (fit : thresholdAt p n < 2^w) :
    ∃ t, Exec w storeTarget s t 5 ∧ t.mem (thresholdAt p n) = .inr τ ∧
      t.regs 0 = s.regs 0 ∧ t.regs 7 = s.regs 7 ∧ ∀ j, j < p → t.mem j = s.mem j := by
  let u := (((s.set 4 (.inl (p+1))).set 4 (.inl (p+1+n))).set 4
    (.inl (p+1+n+n))).set 4 (.inl (thresholdAt p n))
  have val : u.regs 15 = .inr τ := target
  have ptr : u.regs 4 = .inl (thresholdAt p n) := rfl
  have wr := Exec.store (k := w) (x := u) (addr := 4) (src := 15) (a := thresholdAt p n)
    (by simp [address,ptr,fit]) (by rw [val]; rfl)
  unfold thresholdAt at fit
  refine ⟨_,thenDo 4 (exec_wordAdd dst one (by omega)) <|
    thenDo 3 (exec_wordAdd (u := p+1) (v := n) rfl (by exact dim) (by omega)) <|
    thenDo 2 (exec_wordAdd (u := p+1+n) (v := n) rfl (by exact dim) (by omega)) <|
    thenDo 1 (exec_wordAdd (u := p+1+n+n) (v := n) rfl (by exact dim) fit) wr,
    (Function.update_self ..).trans val,rfl,rfl,?_⟩
  exact fun j hj => Function.update_of_ne (by unfold thresholdAt; omega : j ≠ thresholdAt p n) _ _

def sendWithTarget : Block := .seq (loadAt 15 8 4 1) (.seq send storeTarget)

theorem sendWithTarget_spec (h : Send n f B p l.length s)
    (data : Edits f B l s) (diag : Holds s (piv f B) d)
    (cap : l.length ≤ B) (sep : p+4 ≤ f) (fit : piv f B+n < 2^w)
    (target : s.mem (p+1) = .inr τ)
    (room : thresholdAt (p+(cellsEnc.encode (cells l d)).length) n < 2^w) :
    let q := p+(cellsEnc.encode (cells l d)).length
    ∃ t, Exec w sendWithTarget s t (21*l.length+7*n+29+7) ∧
      OutputsSlice t.mem p (cellsEnc.encode (cells l d)) ∧
      t.regs 0 = .inl 0 ∧ (∀ j, j < p → t.mem j = s.mem j) ∧
      t.mem (thresholdAt q n) = .inr τ := by
  let u := (s.set 8 (.inl (p+1))).set 15 (.inr τ)
  have load : Exec w (loadAt 15 8 4 1) s u 2 :=
    exec_loadFieldAt h.start h.one (by unfold thresholdAt at room; omega) target
  have hu : Send n f B p l.length u :=
    ⟨⟨h.one,h.len⟩,h.zero,h.start,h.ret,h.row,h.col,h.weight,h.pivot,h.dim,h.size⟩
  obtain ⟨v,run,out,_,zero,rest,last⟩ := send_spec hu
    ⟨data.row,data.col,data.weight⟩ diag cap sep fit
  obtain ⟨t,save,cell,z,_,mem⟩ := storeTarget_spec
    ((Frame.saved run.within 1 (by decide)).trans hu.one) last
    ((Frame.saved run.within 14 (by decide)).trans hu.dim)
    ((Frame.saved run.within 15 (by decide)).trans (show u.regs 15 = .inr τ from rfl)) room
  rw [show 21*l.length+7*n+29+7 = 2+((21*l.length+7*n+29)+5) by omega]
  exact ⟨_,load.seq (run.seq save),keepSlice out (fun i hi => mem _ (by omega)),
    z.trans zero,fun j hj => (mem _ (by omega)).trans (rest j hj),cell⟩

end
end GraphAlgorithms.Elim.Incidence.Machine

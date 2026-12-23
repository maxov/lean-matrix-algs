import Algorithms.Matrix.Vector.Readback
import Applications.Cut.Uniform.Solver.Online
import Applications.Cut.Uniform.Solver.Occupation

/-! Copy an accepted vector from its returned pointer and overwrite
the occupation buffer with lower dyadic square roots. Both halves of
the call use the same local register numbering. -/
noncomputable section
namespace UniformCut.RAM.RateLoop
open MatrixAlgorithms RAMLib RAMLib.Algebraic RAMLib.Registers Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n prec w v h p j : ℕ} {s : Data real 15} {y : Vec n}

def feedback (n prec p : ℕ) : Code real 15 :=
  .seq (Readback.copy n p) (.seq (.op (.const 1 (.word prec))) roots)

def feedbackTime (n prec : ℕ) := 7*n+8+rootTime n prec

theorem feedback_spec (ptr : s.regs 3 = .inl j)
    (data : ∀ i, s.mem (j+1+i.val) = .inr (y i))
    (below : p+n ≤ j) (endAt : j+(n+2) ≤ 2^v) (fit : SDD.rootSteps prec < 2^v) :
    ∃ t, Exec v (feedback n prec p) s t (feedbackTime n prec) ∧
      (∀ i, t.mem (p+i.val) = .inr (SDD.roundedRoot prec (y i))) ∧
      (∀ i, i < p ∨ p+n ≤ i → t.mem i = s.mem i) := by
  have bits : prec < 2^v := by unfold SDD.rootSteps at fit; omega
  obtain ⟨d,copy,out,len,base,rest⟩ := Readback.copy_spec ptr data below endAt
  obtain ⟨t,run,result,fr⟩ := roots_spec (s := d.set 1 (.inl prec)) (prec := prec) rfl
    (n := n) (b := p) (by exact len) (by exact base) fit (by omega) y out
  rw [feedbackTime,show 7*n+8+rootTime n prec = 7*n+7+(1+rootTime n prec) by omega]
  exact ⟨_,copy.seq ((exec_word bits).seq run),result,fun i hi => (fr i hi).trans (rest i hi)⟩

def locals : Fin 15 ↪ Fin 25 :=
  (Registers.initial (show 15 ≤ 25 by decide)).trans
    ((Equiv.swap 3 20).trans (Equiv.swap 8 21)).toEmbedding

def sampler : Fin 9 ↪ Fin 25 := (Registers.initial (show 9 ≤ 15 by decide)).trans locals

def update (n prec p : ℕ) := rename locals (feedback n prec p)

structure Updated (s t : Data real 25) (w h p : ℕ) (x : Vec n) : Prop where
  vector : ∀ i, t.mem (p+i.val) = .inr (x i)
  frame : ∀ j, j < p ∨ h+25+2^w ≤ j → t.mem j = s.mem j
  regs : ∀ j, (∀ i, locals i ≠ j) → t.regs j = s.regs j

theorem update_spec {x z : Data real 25} (out : Solve.Returned sampler h w x z y)
    (below : p+n ≤ h) (space : h+25+2^w ≤ 2^v) (fit : SDD.rootSteps prec < 2^v) :
    ∃ t, Exec v (update n prec p) z t (feedbackTime n prec) ∧
      Updated x t w h p (fun i => SDD.roundedRoot prec (y i)) := by
  obtain ⟨j,ptr,lo,hi,data⟩ := out.vector
  obtain ⟨t,go,ans,keep⟩ := feedback_spec (s := view locals z) (y := y) (j := j) (p := p)
    ptr data (by omega) (by omega) fit
  exact ⟨_,Registers.exec locals (x := z) go,ans,
    fun i hi => (keep i (by omega)).trans (out.frame i (by omega)),
    fun j hj => (other locals z t j hj).trans
      (out.regs j (fun i => hj (Registers.initial (show 9 ≤ 15 by decide) i)))⟩

end UniformCut.RAM.RateLoop

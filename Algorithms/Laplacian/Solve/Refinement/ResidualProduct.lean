import Algorithms.Machine.Memory.Scratch
import Algorithms.Laplacian.Solve.Refinement.ResidualScore

namespace GraphAlgorithms.Refinement
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section
variable {s t : D} {w n p q u : ℕ} {τ : ℝ} {a : Problem}

abbrev thresholdAt (p n : ℕ) := p+1+n+n+n

def productArgs : Block :=
  .seq (.op (.copy 2 14)) <| .seq (.op (.copy 7 0)) <|
  .seq (.op (.alu .wordAdd 5 ![17,1])) <| .seq (.op (.alu .wordAdd 4 ![5,14])) <|
  .seq (.op (.copy 16 4)) <| .seq (.op (.alu .wordAdd 18 ![4,14])) <|
  .seq (.op (.alu .wordAdd 18 ![18,14])) (.op (.load 18 18))

theorem productArgs_spec (zero : s.regs 0 = .inl 0) (one : s.regs 1 = .inl 1)
    (ptr : s.regs 17 = .inl p) (dim : s.regs 14 = .inl n)
    (target : s.mem (thresholdAt p n) = .inr τ) (fit : thresholdAt p n < 2^w) :
    ∃ t, Exec w productArgs s t 8 ∧ Args t n n 0 (p+1) (p+1+n) ∧
      t.regs 16 = .inl (p+1+n) ∧ t.regs 18 = .inr τ := by
  unfold thresholdAt at fit
  refine ⟨_,thenDo 7 (exec_copy dim (by omega)) <|
    thenDo 6 (exec_copy (n := 0) (by exact zero) (Nat.two_pow_pos w)) <|
    thenDo 5 (exec_wordAdd (u := p) (v := 1) (by exact ptr) (by exact one) (by omega)) <|
    thenDo 4 (exec_wordAdd (u := p+1) (v := n) rfl (by exact dim) (by omega)) <|
    thenDo 3 (exec_copy (n := p+1+n) rfl (by omega)) <|
    thenDo 2 (exec_wordAdd (u := p+1+n) (v := n) rfl (by exact dim) (by omega)) <|
    thenDo 1 (exec_wordAdd (u := p+1+n+n) (v := n) rfl (by exact dim) fit)
      (exec_read (a := thresholdAt p n) (v := .inr τ) rfl target fit rfl),
    ⟨⟨one,rfl⟩,zero,dim,rfl,rfl,rfl⟩,rfl,rfl⟩

def residualProduct : Block := .seq (.op (.const 0 (.word 0))) <|
  .seq (LapMatrix.locate false) (.seq productArgs Edges.shifted)

theorem residualProduct_spec {y : Vec a.n} (sys : OutputsSlice s.mem 0 (enc.encode a))
    (ptr : s.regs 17 = .inl p) (vec : Holds s (p+1) y) (target : s.mem (thresholdAt p a.n) = .inr τ)
    (sep : cache a ≤ p) (fit : thresholdAt p a.n < 2^w) :
    ∃ t, ExecWithin w residualProduct s t (1+(14+(8+(17*a.n+38*a.m+24)))) ∧
      t.regs 1 = .inl 1 ∧ t.regs 14 = .inl a.n ∧ t.regs 16 = .inl (p+1+a.n) ∧
      t.regs 15 = .inl (LapMatrix.rhs false a.n a.m) ∧ t.regs 17 = .inl p ∧
      t.regs 18 = .inr τ ∧ Holds t (p+1+a.n) (a.A *ᵥ y) ∧
      (∀ j, j < p+1+a.n → t.mem j = s.mem j) := by
  have edge : number a+1 = cache a := rfl
  unfold thresholdAt at fit
  obtain ⟨cells,_,_⟩ := unpack a sys
  let u := s.set 0 (.inl 0)
  obtain ⟨v,loc,h,dim,rhs,mem⟩ := LapMatrix.locate_spec false (a := a.toRequest) (s := u)
    rfl cells (by omega : number a < 2^w)
  have start := Frame.scratch loc.within {j | j ≠ 0 ∧ j ≠ 17} (by decide)
  have vptr : v.regs 17 = .inl p := (start.reg 17 (by decide)).trans ptr
  obtain ⟨d,args,hdr,out,τd⟩ := productArgs_spec
    ((start.reg 0 (by decide)).trans (rfl : u.regs 0 = .inl 0))
    h.ptr.one vptr dim ((congrFun mem _).trans target) fit
  have f := Frame.scratch args.within {j | j.val < 14 ∨ j = 16 ∨ j = 18} (by decide)
  have before : d.mem = s.mem := f.mem_eq.trans mem
  have mat : OutputsSlice d.mem 0 (a.G.cells ++ vectorEnc.encode (List.ofFn a.x)) := by
    rw [before]; exact cells
  have sp : Space w a.n a.n 0 (p+1) (p+1+a.n)
      (a.G.cells ++ vectorEnc.encode (List.ofFn a.x)) := by
    refine ⟨?_,le_rfl,by omega⟩
    change 0+(LapMatrix.enc.encode a.toRequest).length < _
    rw [LapMatrix.length]
    have h := (LapMatrix.positions false a.n a.m).2.2.2
    change LapMatrix.stop a.n a.m ≤ number a at h
    omega
  obtain ⟨t,run,_,prod,k,rest⟩ := Edges.shifted_spec a.G a.x (x := y) hdr sp mat
    (fun j => (congrFun before _).trans (vec j))
  exact ⟨_,(exec_word (Nat.two_pow_pos w)).within.seq (loc.within.seq (args.within.seq run)),
    (k 1 (by decide)).trans hdr.one,(k 14 (by decide)).trans hdr.rows,
    (k 16 (by decide)).trans out,(k 15 (by decide)).trans ((f.reg 15 (by decide)).trans rhs),
    (k 17 (by decide)).trans ((f.reg 17 (by decide)).trans vptr),(k 18 (by decide)).trans τd,
    prod,fun j hj => (rest j (.inl hj)).trans (congrFun before j)⟩

end
end GraphAlgorithms.Refinement

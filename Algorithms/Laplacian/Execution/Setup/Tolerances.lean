import Algorithms.Laplacian.Execution.Setup.Header
import Algorithms.Machine.IntegerSearch.Count

/-! Round the confidence and reciprocal factor accuracy upwards. Double
a field value for the solver precision to avoid an exponential word. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online
noncomputable section

variable {n m w : ℕ} {G : Graph n m} {b : Vec n} {δ η ε : ℝ} {s : D}

def roundUp (arg dst : Reg) : Block :=
  .seq (.op (.const 14 (.rational 0))) (countUntil arg 1 14 10 dst)

theorem round_spec {arg dst : Reg} {x : ℝ} (input : s.regs arg = .inr x)
    (one : s.regs 1 = .inl 1) (unit : s.regs 10 = .inr 1)
    (fit : ⌈x⌉₊ < 2^w) (ne : dst ≠ 14) (a : arg ∉ ({dst,14} : Set Reg))
    (o : (1 : Reg) ∉ ({dst,14} : Set Reg)) (u : (10 : Reg) ∉ ({dst,14} : Set Reg)) :
    ∃ t, Exec w (roundUp arg dst) s t (4*⌈x⌉₊+4) ∧
      t.regs dst = .inl ⌈x⌉₊ ∧ Frame {dst,14} ∅ s t := by
  let y := s.set 14 (.inr 0)
  have ai : y.regs arg = .inr x := by
    have : arg ≠ 14 := by simp at a; exact a.2
    simp [y,Data.set,this,input]
  obtain ⟨t,run,count,_,frame⟩ := countUntil_spec (s := y) (count := dst) (inc := 10)
    (one := 1) (value := 14) (fun i => (i:ℝ)) ai (by exact one) (by rw [Nat.cast_zero]; rfl)
    (fun i d f _ => ⟨1,(f.reg 10 u).trans unit,by simp⟩)
    (fun _ => Nat.lt_ceil.symm) fit ne a o
  rw [show 4*⌈x⌉₊+4 = 1+(4*⌈x⌉₊+3) by omega]
  exact ⟨_,exec_zero.seq run,count,((Frame.set ..).mono (by simp) le_rfl).trans frame⟩

def logarithm : Block :=
  .seq (.op (.const 14 (.rational 1))) (countUntil 9 1 14 14 13)

theorem log_spec (input : s.regs 9 = .inr ε⁻¹) (one : s.regs 1 = .inl 1)
    (fit : precision ε < 2^w) :
    ∃ t, Exec w logarithm s t (4*precision ε+4) ∧
      t.regs 13 = .inl (precision ε) ∧ Frame {13,14} ∅ s t := by
  let y := s.set 14 (.inr 1)
  have cut (i : ℕ) : (2:ℝ)^i < ε⁻¹ ↔ i < precision ε := by
    rw [precision,Nat.lt_clog_iff_pow_lt Nat.one_lt_two,Nat.lt_ceil]
    simp
  obtain ⟨t,run,count,_,frame⟩ := countUntil_spec (s := y) (count := 13) (inc := 14)
    (one := 1) (value := 14) (arg := 9) (fun i => (2:ℝ)^i) (by exact input) (by exact one)
    (by rw [pow_zero]; rfl) (fun i d _ h => ⟨_,h,by rw [pow_succ,mul_two]⟩)
    cut fit (by decide) (by decide) (by decide)
  rw [show 4*precision ε+4 = 1+(4*precision ε+3) by omega]
  exact ⟨_,exec_one.seq run,count,((Frame.set ..).mono (by simp) le_rfl).trans frame⟩

structure Counts (δ η ε : ℝ) (s : D) : Prop where
  a : s.regs 11 = .inl ⌈δ⌉₊
  c : s.regs 12 = .inl ⌈η⁻¹⌉₊
  p : s.regs 13 = .inl (precision ε)

def parameters : Block := .seq (roundUp 7 11) (.seq (roundUp 8 12) logarithm)
def paramTime (δ η ε : ℝ) := 4*⌈δ⌉₊+4+(4*⌈η⁻¹⌉₊+4+(4*precision ε+4))

theorem parameters_spec (h : Header n m s) (v : Values δ η ε s) (room : Room n m w δ η ε) :
    ∃ t, Exec w parameters s t (paramTime δ η ε) ∧ Header n m t ∧ Counts δ η ε t ∧
      t.mem = s.mem := by
  obtain ⟨u,d,hd,f⟩ := round_spec (dst := 11) v.exp h.one v.unit room.d
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨y,c,hc,g⟩ := round_spec (dst := 12) ((f.reg 8 (by decide)).trans v.factor)
    ((f.reg 1 (by decide)).trans h.one) ((f.reg 10 (by decide)).trans v.unit) room.c
    (by decide) (by decide) (by decide) (by decide)
  obtain ⟨t,p,hp,i⟩ := log_spec (((f.union g).reg 9 (by decide)).trans v.solve)
    (((f.union g).reg 1 (by decide)).trans h.one) room.p
  have l := (f.union g).union i
  exact ⟨_,d.seq (c.seq p),⟨(l.reg _ (by decide)).trans h.zero,(l.reg _ (by decide)).trans h.one,
    (l.reg _ (by decide)).trans h.edges,(l.reg _ (by decide)).trans h.vertices,
    (l.reg _ (by decide)).trans h.ptr,(l.reg _ (by decide)).trans h.next,(l.reg _ (by decide)).trans h.last⟩,
    ⟨((g.union i).reg _ (by decide)).trans hd,(i.reg _ (by decide)).trans hc,hp⟩,
    funext fun j => l.mem j (by simp)⟩

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact.Setup

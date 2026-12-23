import Applications.Discrepancy.Gaussian.Taylor.Test

/-! The scan reads only the two coefficient vectors. It leaves
the table and the bisection registers unchanged between queries. -/
namespace MatrixDiscrepancy.Gaussian.Exact.RAM.Translate
open MatrixDiscrepancy.Gaussian.Exact.Translation
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p q i j k : ℕ} {s a t : X} {A : Table n}
    {x : ℚ} {v : Vector G m} {c : Fin m}

def program : Prog :=
  .seq (.op (.const 39 (.word 0))) <| .seq (.op (.const 40 (.word 1)))
    (.loop (belowLength 39 33) step)

def cost (m : ℕ) := 1+(1+(m*(rate m+2)+2))

abbrev changes : Set (Fin 48) := {l | l < 32 ∨ l = 38 ∨ l = 39 ∨ l = 40}

theorem program_spec (h : Input s w p q v x) (fit : 1 < 2^w) :
    ∃ t, ExecWithin w program s t (cost m) ∧ t.regs 40 = .inl (check v x).toNat ∧
      Frame changes ∅ s t := by
  let a := (s.set 39 (.inl 0)).set 40 (.inl 1)
  have start : Progress w p q v x 0 a :=
    ⟨⟨⟨h.len,h.one,h.re,h.im,h.fit,h.realData.keep rfl,h.endFit,h.imagData⟩,h.arg⟩,
      rfl,by rw [ok_zero]; rfl⟩
  obtain ⟨t,run,g⟩ := scan 39 33 h.fit (Progress w p q v x)
    (fun _ _ r => ⟨r.idx,r.len⟩) start (fun _ _ r lt => step_spec r lt)
  have go : ExecWithin w program s t (cost m) :=
    (exec_word (Nat.two_pow_pos w)).within.seq ((exec_word fit).within.seq run)
  exact ⟨_,go,by rw [g.flag,ok_end],Frame.scratch go _ (by decide)⟩

abbrev Cache (s : X) (w p q : ℕ) (A : Table n) := Vectors s w p q (coeffRun A)

def query : Prog := .seq (.op (.alu .mul 38 ![41,41])) program

theorem query_spec (h : Cache s w p q A) (val : s.regs 41 = .inr x) :
    ∃ t, ExecWithin w query s t (1+cost (n+1)) ∧ t.regs 40 = .inl (scaleTest A x).toNat ∧
      Frame changes ∅ s t := by
  let a := s.set 38 (.inr (x*x))
  have g : Input a w p q (coeffRun A) (x*x) :=
    ⟨⟨h.len,h.one,h.re,h.im,h.fit,h.realData.keep rfl,h.endFit,h.imagData⟩,rfl⟩
  obtain ⟨t,run,out,_⟩ := program_spec g ((Nat.le_add_left 1 n).trans_lt h.fit)
  have e : ExecWithin w query s t (1+cost (n+1)) := (exec_mul val val).within.seq run
  exact ⟨_,e,by rw [out,scale_eq],Frame.scratch e _ (by decide)⟩

end
end MatrixDiscrepancy.Gaussian.Exact.RAM.Translate

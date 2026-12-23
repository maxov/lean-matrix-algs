import Algorithms.Laplacian.Variants.Grid.Agreement
import Algorithms.Machine.Algebraic.Spill.Slice

/-! A checked shifted solve inside a caller's live memory. The private
region starts with 25 register slots, followed by the request, scratch
and compact random pool. No other initialization is needed. -/
noncomputable section
namespace GraphAlgorithms.Elim.Incidence.Machine.Stream
open MatrixAlgorithms MatrixAlgorithms.SparseFactor RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m r k w v h : ℕ} {s : Data real 6}
    {x : ℕ → Fin (Discrete.alphabet n m r k)}

def resident (h : ℕ) : Code real 6 :=
  Spill.runSlice h (.seq (.op (.const 0 (.word 0))) checkProgram) 17

theorem resident_spec (G : Graph n m) (d b : Vec n) (p : ℕ)
    (pos : ∀ i, 0 < d i) (hr : 0 < r) (hn : 0 < n) (hw : Wide n m r p k w) (τ : ℝ)
    (room : h+25+2^w ≤ 2^v)
    (front : OutputsSlice s.mem (h+25) (checkedJob (systemInput G d b p) τ r k).front)
    (pool : ∀ j, j < Discrete.count n m r k →
      s.mem (h+25+((Radix.layout (systemInput G d b p) r).pool+j)) = .inl (x j).val)
    (good : Discrete.ShiftedGood G d r k (Discrete.path x Fin.succ (Elim.setup G d pos r hr))) :
    let a := systemInput G d b p
    let z := (Discrete.path x Fin.succ (Elim.setup G d pos r hr)).1
    ∃ F : Raw n n, ∃ t, Represents z F ∧ ExecWithin v (resident h) s t (10*fuel n m r k p+6) ∧
      let result := (List.ofFn (Refinement.answer a F),Refinement.verdict a (Refinement.answer a F) τ)
      slice 3 Refinement.checkedEnc v result t ∧
      (∀ j, t.regs 3 = .inl j → h+25 ≤ j ∧ j+(Refinement.checkedEnc.encode result).length ≤ h+25+2^w) ∧
      ∀ j, j < h ∨ h+25+2^w ≤ j → t.mem j = s.mem j := by
  let init : Data real 25 := Spill.state 25 h s.mem
  have cells : OutputsSlice (init.set 0 (.inl 0)).mem 0
      (checkedJob (systemInput G d b p) τ r k).front := by
    intro i hi
    rw [zero_add]
    exact front i hi
  obtain ⟨F,t,j,rep,le,go,out⟩ := checked_block G d b p (init := init.set 0 (.inl 0))
    pos hr hn hw τ rfl cells pool good
  have run : ExecWithin (M := real) w (.seq (.op (.const 0 (.word 0))) checkProgram) init t
      (fuel n m r k p) := ⟨_,by omega,(exec_word (Nat.two_pow_pos w)).seq go⟩
  obtain ⟨u,call,ans,area,keep⟩ := Spill.runSlice_spec (s := s) room run out
  exact ⟨F,u,rep,call,ans,area,keep⟩

/-- Reuse a compact pool on every call whose indexed reference result
is known. Both successful and rejected verdicts are transferred. -/
theorem resident_agreement (G : Graph n m) (d b : Vec n) (p : ℕ)
    (pos : ∀ i, 0 < d i) (hn : 0 < n) (hw : Wide n m (logCopies n k) p k w) (τ : ℝ)
    (room : h+25+2^w ≤ 2^v)
    (front : OutputsSlice s.mem (h+25) (checkedJob (systemInput G d b p) τ (logCopies n k) k).front)
    (words : Discrete.Words n m (logCopies n k) k (Discrete.alphabet n m (logCopies n k) k))
    (pool : ∀ i, s.mem (h+25+((Radix.layout (systemInput G d b p) (logCopies n k)).pool+i.val)) =
      .inl (words i).val)
    (fast : Sampler.Fast G d pos k (Discrete.tickets G d pos (logCopies_pos n k) (k := k) words))
    (y : Vec n) (flag : Bool)
    (answer : let req := request G d pos (logCopies_pos n k) b p (Discrete.tickets G d pos (logCopies_pos n k) (k := k) words)
      Clock.readSlice (M := real) w (Machine.checked.program 17) (workLimit n m k p)
        (.initList (.inl 0) (targetEnc.encode (req,τ))) (n+2) =
          some (Refinement.checkedEnc.encode (List.ofFn y,flag))) :
    ∃ t, ExecWithin v (resident h) s t (10*fuel n m (logCopies n k) k p+6) ∧
      slice 3 Refinement.checkedEnc v (List.ofFn y,flag) t ∧
      (∀ j, t.regs 3 = .inl j → h+25 ≤ j ∧ j+(n+2) ≤ h+25+2^w) ∧
      ∀ j, j < h ∨ h+25+2^w ≤ j → t.mem j = s.mem j := by
  have good := (Sampler.fast_iff G d pos (k := k) words).mp fast
  obtain ⟨F,t,rep,go,out,area,keep⟩ := resident_spec G d b p pos (logCopies_pos n k)
    hn hw τ room front (x := Random.stream words) (by
      intro j hj
      rw [Random.stream_at _ hj]
      exact pool ⟨j,hj⟩) good
  rw [← Discrete.outcome_tickets G d pos (logCopies_pos n k) (k := k) words] at rep
  have result := indexed_answer G d b pos τ hw fast rep
  have eq := Refinement.checkedEnc.injective (Option.some.inj (result.symm.trans answer))
  rw [eq] at out area
  rw [checked_length] at area
  exact ⟨t,go,out,area,keep⟩

end GraphAlgorithms.Elim.Incidence.Machine.Stream

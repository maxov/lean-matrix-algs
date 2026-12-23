import Algorithms.Laplacian.Solve.Refinement.Encode
import Algorithms.Laplacian.Variants.Grid.Checked

/-! Construct the exact front of a checked grid job. The random pool
is separate and may be filled before or after this pass. -/
noncomputable section
namespace GraphAlgorithms.Elim.Incidence.Machine.Stream
open MatrixAlgorithms Kernel Encode RAMLib RAMLib.Algebraic Record.Prefix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {w lo r k : ℕ} {s : D} {a : Refinement.Problem} {u : Refinement.Columns}

def frontSize (n m : ℕ) := COO.width m+n+1+n+1+3+1

theorem front_length (a : Refinement.Problem) (τ : ℝ) (r k : ℕ) :
    (checkedJob a τ r k).front.length = frontSize a.n a.m := by
  change (parameters a r k ++ [Sum.inr (α := ℕ) τ]).length = _
  rw [parameters,List.length_append,List.length_append,Refinement.size]
  rfl

theorem front_fits (a : Refinement.Problem) (hn : 0 < a.n) (hw : Wide a.n a.m r a.bits k w) :
    frontSize a.n a.m < 2^w := by
  have sep := front_before_pool a r k 0 hn
  rw [front_length] at sep
  have fit := (Radix.space a r (width_limits hw).2.1).2.2.1
  have eq := (Radix.layout a r).layout
  omega

def storeRequest (u : Refinement.Columns) (n m p r k lo : ℕ) (τ : ℚ) : Block :=
  Registers.rename (Registers.initial (by decide : 7 ≤ 24)) <|
    build lo <| .seq (.seq (u.write n m p)
      (.seq (word r) (.seq (word (Discrete.alphabet n m r k)) (word (Discrete.limit n m r k)))))
      (rational τ)

theorem storeRequest_spec (input : u.Stored a s) (safe : u.Before a.n a.m lo)
    (hw : Wide a.n a.m r a.bits k w) (wide : lo+frontSize a.n a.m < 2^w) (τ : ℚ) :
    ∃ t, ExecWithin w (storeRequest u a.n a.m a.bits r k lo τ) s t (21*a.m+14*a.n+62) ∧
      OutputsSlice t.mem lo (checkedJob a τ r k).front ∧
      (∀ j, j < lo ∨ lo+frontSize a.n a.m ≤ j → t.mem j = s.mem j) ∧
      ∀ i : Reg, 7 ≤ i.val → t.regs i = s.regs i := by
  obtain ⟨size,space,alpha,_⟩ := width_limits hw
  obtain ⟨num,_,bits⟩ := fits_scale a r size
  have fit := (Radix.space a r space).2.2.1
  have bound := room a (d := Discrete.limit a.n a.m r k) fit (min_le_left ..)
  have data := Refinement.Columns.write_spec input safe wide (Nat.le_add_right ..) (by omega)
  have extra := (word_spec (s := localData s) (lo := lo) wide num).seq
    ((word_spec wide alpha).seq (word_spec wide (by omega : Discrete.limit a.n a.m r k < 2^w)))
  have len := front_length a τ r k
  have write := (data.seq extra).seq (rational_spec wide τ)
  have inc : 1 < 2^w := by unfold frontSize at wide; omega
  obtain ⟨d,go,out,rest⟩ := build_spec write inc (Nat.add_le_add_left len.le _) wide
  obtain ⟨t,run,eq,keep⟩ := Registers.invokeWithin (x := s) (by decide : 7 ≤ 24) go
  subst d
  exact ⟨_,run.mono (by omega),out,fun j hj => rest j (by rw [← len] at hj; exact hj),keep⟩

end GraphAlgorithms.Elim.Incidence.Machine.Stream

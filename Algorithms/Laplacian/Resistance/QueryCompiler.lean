import Algorithms.Laplacian.Resistance.Schedule
import Algorithms.Laplacian.Resistance.Verified
import Computation.Parameters.Cache.Metered

/-! A fixed compiler for the resistance table with the same random-bit
budget as the indexed source program. Compile the argument registers
separately so that both sampling loops retain their exact structure. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms Elim Elim.Accelerated Elim.Incidence RAMLib Parameters
variable {α : Type} {p : ℕ} {E : Context α p} {h n m r K Y : α → ℕ} {R : α → ℕ → Prop}

theorem afterPrep_metered (hh : Word E h) (hn : Word E n) (hm : Word E m) (hr : Word E r)
    (hk : Word E K) (hy : Word E Y)
    (alloc : ∀ x w, R x w → ∃ u, Allocation (n x) (m x) (r x) (K x) (Y x) (h x) u w) :
    Metered E R (fun x => afterPrep (h x) (n x) (m x) (r x) (K x) (Y x))
      (fun x => bitCount (n x) (m x) (r x) (K x)) := by
  have copies := logCopies_word hn hk
  have off := Machine.Stream.poolOffset_word hn hm copies
  have first := Metered.generate (R := R) slots ((hh.add (.const 24)).add off)
    (Discrete.count_word hn hm copies hk) (Discrete.bits_word hn hm copies hk)
    (fun x w valid => (alloc x w valid).choose_spec.ticketSpace)
  have second := Metered.generate (R := R) slots (tapeBase_word hm) (hr.mul hm) (.const 1)
    (fun x w valid => (alloc x w valid).choose_spec.signSpace)
  exact (first.seq (second.seq (.cpu (process_template hh hn hm hr hk hy)))).congr
    (fun x => by simp only [bitCount,Machine.Stream.queries,one_mul,Nat.add_zero])

theorem online_metered (hh : Word E h) (hn : Word E n) (hm : Word E m) (hr : Word E r)
    (hk : Word E K) (hy : Word E Y)
    (alloc : ∀ x w, R x w → ∃ u, Allocation (n x) (m x) (r x) (K x) (Y x) (h x) u w) :
    Metered E R (fun x => online (h x) (n x) (m x) (r x) (K x) (Y x))
      (fun x => bitCount (n x) (m x) (r x) (K x)) := by
  exact ((Metered.cpu (.fixed preprocess)).seq
    (afterPrep_metered hh hn hm hr hk hy alloc)).congr (fun _ => Nat.zero_add _)

end GraphAlgorithms.Graph.Resistance

namespace GraphAlgorithms.Graph.Resistance.Request
open MatrixAlgorithms Elim Elim.Accelerated Elim.Incidence RAMLib Parameters
open Online Online.Flat
open Cslib.GenericRAM.Algebraic
variable {r : ℕ}

namespace Driver
variable {R : Dimensions → ℕ → Prop} {N : Dimensions → ℕ}
  {family : Dimensions → Flat.Block 32}

def Requests (D : Driver r) (R : Dimensions → ℕ → Prop) (N : Dimensions → ℕ) (i : ℕ) :=
  ∀ (d : Dimensions) (w : ℕ) (two : 2^1 < 2^w), Parameters.width d.size i ≤ w → R d w →
    Metered.Requests Dimensions.bank d D.enough (Source.coin w two) D.body (N d)

/-- Cache the template literals once. Both preprocessing and any
deterministic loader are included in the all-clock bit bound. -/
theorem compileMetered (h : Metered Dimensions.bank R family N) :
    ∃ i literals, ∃ D : Driver (56+literals+i), D.Cached family i literals ∧ D.Requests R N i := by
  obtain ⟨n,k,build⟩ := h.compile
  obtain ⟨c,ok⟩ := build (56+n+k) (by omega)
  exact ⟨k,n,⟨by omega,c⟩,fun d s wide => (ok d s wide).1,
    fun d w two wide => (ok d (Source.coin w two) wide).2 w two rfl⟩

end Driver

namespace Dimensions
variable (d : Dimensions)

def TapeRoom (w : ℕ) :=
  ∃ u, Allocation d.n d.m d.count d.K d.Y (batchEnd d.n d.m d.count) u w

def coins := bitCount d.n d.m d.count d.K

def tail := finishPairs d.n d.m d.count d.K d.Y

theorem tail_metered : Metered bank TapeRoom tail coins := by
  obtain ⟨hn,hm,hk,hy⟩ := args
  have generate := afterPrep_metered (R := TapeRoom) (batchEnd_word hn hm count_word)
    hn hm count_word hk hy (fun _ _ h => h)
  exact (generate.seq (.cpu (.fixed storeScale))).congr (fun _ => Nat.add_zero _)

theorem metered : Metered bank TapeRoom build coins := by
  have start := Metered.cpu (R := TapeRoom) schedule_template
  exact (start.seq ((Metered.cpu (.fixed preprocess)).seq tail_metered)).congr
    (fun _ => by simp only [Nat.zero_add])

end Dimensions

/-- Every clock, including clocks beyond the advertised deadline.
No compiler slowdown enters this bound. -/
def BitBudget (prog : Program r) (w : ℕ) (xs : Cells) (d : Dimensions) :=
  (∀ wide : 2^1 < 2^w, QueryLimit (step (Source.coin w wide) prog)
    (0,initialState r xs) (bitCount d.n d.m d.count d.K)) ∧
  bitCount d.n d.m d.count d.K ≤ 700000*(cubic d.n d.m d.K*levels (d.m+d.n) d.K)+d.count*d.m

end GraphAlgorithms.Graph.Resistance.Request

import Algorithms.Laplacian.Sparsification.Program
import Algorithms.Laplacian.Resistance.QueryCompiler

/-! Random bits are charged only for the three sampled tables.
The same compiler handles the connected subroutine and the general graph program. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Machine
open MatrixAlgorithms RAMLib RAMLib.Online
open Cslib.GenericRAM.Algebraic GraphAlgorithms.Elim GraphAlgorithms.Elim.Accelerated
open Resistance
open RAMLib.Parameters (Metered Word Context)

namespace Dimensions
variable {α : Type} {p : ℕ} {E : Context α p} {f : α → Dimensions} {R : α → ℕ → Prop}

def coins (d : Dimensions) :=
  bitCount d.n d.m d.count d.K + drawBits d.m d.requested d.K * d.requested

private theorem last_stage
    (ha : Word E (fun x => (f x).scores)) (hm : Word E (fun x => (f x).m))
    (hj : Word E (fun x => (f x).requested)) (hk : Word E (fun x => (f x).K))
    (space : ∀ x w, R x w → (f x).Space w) :
    Metered E R (fun x => finalStage (f x).scores (f x).m (f x).requested (f x).K)
      (fun x => drawBits (f x).m (f x).requested (f x).K * (f x).requested) := by
  have size : Word E (fun x => 2*(f x).m*(f x).requested*(f x).K) := by parameter_arith
  have prec : Word E (fun x => drawBits (f x).m (f x).requested (f x).K) := by
    unfold drawBits
    parameter_arith
  have base := firstTicket_word ha hm
  have radix := prec.pow_two size.poly.clog
  have fit (x : α) (w : ℕ) (ok : R x w) :
      firstTicket (f x).scores (f x).m + (f x).requested < 2^w ∧
      2^drawBits (f x).m (f x).requested (f x).K < 2^w := by
    have cap := (space x w ok).room
    unfold bound output at cap
    exact ⟨by omega,(space x w ok).radix⟩
  exact .seq (.generate scratch base hj prec fit)
    (.cpu (.seq (.word _ hj) (.seq (.word _ radix) (.seq (.word _ base) (.fixed _)))))

theorem metered
    (hn : Word E (fun x => (f x).n)) (hm : Word E (fun x => (f x).m))
    (hk : Word E (fun x => (f x).K)) (hy : Word E (fun x => (f x).Y))
    (space : ∀ x w, R x w → (f x).Space w) :
    Metered E R (fun x => (f x).body) (fun x => (f x).coins) := by
  have r := probes_word hm hk
  have a := batchEnd_word hn hm r
  have q := firstTicket_word a hm
  have online := online_metered (R := R) q hn hm r hk (.const 2)
    (fun x w ok => (space x w ok).budget)
  have last := last_stage (f := f) a hm (draws_word hn hm hk hy) hk space
  exact ((Metered.cpu (schedule_template hm r)).seq
    ((online.seq (.cpu (.fixed collectScores))).seq last)).congr
      (fun _ => by simp only [coins,Nat.add_zero,Nat.zero_add]; rfl)

end Dimensions

end GraphAlgorithms.Graph.Sparsification.Machine

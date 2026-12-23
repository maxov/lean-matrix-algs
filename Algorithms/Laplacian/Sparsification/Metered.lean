import Algorithms.Laplacian.Sparsification.General
import Algorithms.Laplacian.Sparsification.Work
import Algorithms.Laplacian.Resistance.QueryCompiler

/-! Random bits are charged only for the three sampled tables.
The deterministic bypass consumes no fair coins, even with excess fuel. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Machine
open MatrixAlgorithms RAMLib RAMLib.Online
open Cslib.GenericRAM.Algebraic GraphAlgorithms.Elim GraphAlgorithms.Elim.Accelerated
open Resistance Augmentation
open RAMLib.Parameters (Metered Word Context)

namespace Dimensions
variable {α : Type} {p : ℕ} {E : Context α p} {f : α → Dimensions} {R : α → ℕ → Prop}

def coins (d : Dimensions) :=
  bitCount d.n d.m d.count d.K + drawBits d.m d.requested d.K * d.requested

theorem coins_le (d : Dimensions) :
    let L := levels (d.m+d.n) d.K
    d.coins ≤ 700000*(cubic d.n d.m d.K * L) + d.count*d.m +
      (11*L + 2*Nat.clog 2 d.Y)*d.requested :=
  Nat.add_le_add (bitCount_le ..) (Nat.mul_le_mul_right _ (ticket_bits ..))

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

namespace General

def bits (d : Dimensions) :=
  if (expanded d).requested < d.m then (expanded d).coins else 0

theorem metered : Metered Dimensions.bank Space program bits := by
  obtain ⟨hn,hm,hk,hy⟩ := Dimensions.args
  have middle := Dimensions.metered (f := expanded) (R := Space)
    (hn.add (.const 1)) (hm.add hn) hk ((Parameters.Word.const 2).mul hy)
    (fun _ _ space => space.inner)
  have pos : Metered Dimensions.bank Space positive (fun x => (expanded x).coins) :=
    ((Metered.cpu (.rename (Registers.initial (by decide : 24 ≤ 32)) extend_template)).seq
      (middle.seq (.cpu (.fixed (Registers.rename (Registers.initial (by decide : 24 ≤ 32))
        projection))))).congr (fun _ => Nat.zero_add _)
  have count := draws_word (hn.add (.const 1)) (hm.add hn) hk ((Parameters.Word.const 2).mul hy)
  have init : Parameters.Template Dimensions.bank setup :=
    .seq (.op _) (.seq (.word _ hm) (.word _ count))
  refine (Metered.gated (Algebraic.belowLength 3 2)
    (fun d => decide ((expanded d).requested < d.m)) init ?_ pos).congr
      (fun d => by simp only [bits,decide_eq_true_eq])
  intro d w space s
  have cap := space.room
  have end' := space.limit
  unfold Augmentation.start COO.width COO.height COO.weights COO.columns at cap
  unfold last COO.width COO.height COO.weights COO.columns at end'
  have fm : d.m < 2^w := by omega
  have fc : (expanded d).requested < 2^w := by omega
  let z := ((s.set 21 (.inl 0)).set 2 (.inl d.m)).set 3 (.inl (expanded d).requested)
  exact ⟨z,3,(Algebraic.exec_word (Nat.two_pow_pos _)).seq
    ((Algebraic.exec_word fm).seq (Algebraic.exec_word fc)),Algebraic.wordLt_eval fc fm rfl rfl⟩

end General
end GraphAlgorithms.Graph.Sparsification.Machine

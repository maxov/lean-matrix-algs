import Algorithms.Laplacian.Resistance.Online
import Algorithms.Laplacian.Variants.Grid.Parameters

/-! Compile all tape lengths, ticket addresses, solver iteration counts
and private memory offsets from the caller's runtime parameter bank. -/
noncomputable section
namespace GraphAlgorithms.Graph.Resistance
open MatrixAlgorithms Elim Elim.Accelerated Elim.Incidence
open RAMLib RAMLib.Parameters
variable {α : Type} {p : ℕ} {E : Context α p} {h n m r K Y : α → ℕ}

theorem tapeBase_word (hm : Word E m) : Word E (fun x => tapeBase (m x)) := by
  unfold tapeBase COO.width COO.height COO.weights COO.columns
  parameter_arith

theorem batchEnd_word (hn : Word E n) (hm : Word E m) (hr : Word E r) :
    Word E (fun x => batchEnd (n x) (m x) (r x)) := by
  have := tapeBase_word hm
  unfold batchEnd batchBase
  parameter_arith

theorem bits_word (hm : Word E m) (hy : Word E Y) :
    Word E (fun x => bits (m x) (Y x)) := by
  unfold bits
  parameter_arith

theorem factorSetup_template (hh : Word E h) (hn : Word E n) (hm : Word E m) (hk : Word E K) :
    Template E (fun x => factorSetup (h x) (n x) (m x) (K x)) := by
  have r := logCopies_word hn hk
  have alphabet := Discrete.alphabet_word hn hm r hk
  have lim := Discrete.limit_word hn hm r hk
  simp only [factorSetup,zeroVector,zeroEntries,Algebraic.Record.Prefix.build,
    Algebraic.Record.Prefix.word,Algebraic.Record.Prefix.copy]
  parameter_code
  all_goals parameter_arith

theorem process_template (hh : Word E h) (hn : Word E n) (hm : Word E m) (hk : Word E K)
    (hy : Word E Y) :
    Template E (fun x => process (h x) (n x) (m x) (K x) (Y x)) := by
  have setup := factorSetup_template hh hn hm hk
  have builder : Template E (fun x => factorCode (h x)) := hh.runSlice _ _
  have count := bits_word hm hy
  unfold process install connect
  parameter_code

theorem online_uniform (hh : Word E h) (hn : Word E n) (hm : Word E m) (hr : Word E r)
    (hk : Word E K) (hy : Word E Y) :
    Uniform E (fun x => online (h x) (n x) (m x) (r x) (K x) (Y x)) := by
  have copies := logCopies_word hn hk
  have off := Machine.Stream.poolOffset_word hn hm copies
  exact .seq (.generate slots ((hh.add (.const 24)).add off)
      (Discrete.count_word hn hm copies hk) (Discrete.bits_word hn hm copies hk))
    (.seq (.generate slots (tapeBase_word hm) (hr.mul hm) (.const 1))
      (.cpu (process_template hh hn hm hk hy)))

theorem onlineScores_uniform (hh : Word E h) (hn : Word E n) (hm : Word E m) (hr : Word E r)
    (hk : Word E K) (hy : Word E Y) :
    Uniform E (fun x => onlineScores (h x) (n x) (m x) (r x) (K x) (Y x)) :=
  .seq (online_uniform hh hn hm hr hk hy) (.fixed _)

end GraphAlgorithms.Graph.Resistance

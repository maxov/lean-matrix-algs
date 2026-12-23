import Applications.Cut.Uniform.Fixed.Controller
import Applications.Cut.Uniform.Family.Storage
import Algorithms.Graph.FairFlow.Parameters.Builder

/-! Two parameter banks. Initially the graph supplies only its edge
and vertex counts. After sampling, register 24 contains the scale,
which is copied into the third slot. The workspace starts at a fixed
power of two computed from the vertex bit length. -/
noncomputable section
namespace UniformCut.RAM.Fixed
open GraphAlgorithms MatrixAlgorithms SparseTests Work RAMLib RAMLib.Parameters
open GraphAlgorithms.Congestion.Network
open RAMLib.Online
open Family (Dimensions)
open Routing.Partitions

def front : Context Dimensions 2 := ⟨Dimensions.n,fun d => ![d.m,d.n]⟩
def full : Context Dimensions 3 := ⟨Dimensions.n,fun d => ![d.m,d.n,d.b]⟩

def exponent := Classical.choose Dimensions.base_poly
def offset (n : ℕ) := 2^(exponent*bits n)

theorem base_le (d : Dimensions) : Family.base d.n d.m ≤ offset d.n :=
  Classical.choose_spec Dimensions.base_poly d

theorem offset_word {α : Type} {l : ℕ} {E : Context α l} {n : α → ℕ} (h : Word E n) :
    Word E (fun x => offset (n x)) :=
  ((Word.const exponent).mul h.bits).pow_two ((h.poly.log.add (.const 1)).mul exponent)

def before (n : ℕ) := signPhase (Hierarchy.stage (offset n))
def after (n m b : ℕ) : Flat.Block 25 :=
  .seq (.cpu (Family.installAt n m b (offset n)))
    (Numerical.Board.play (Fintype.card (Fin n)) (Fintype.card (Fin m)) (b+1) (offset n))

theorem before_uniform : Uniform front (fun d => before d.n) := by
  have hn : Word front Dimensions.n := Word.arg 1 Dimensions.n_poly
  have addr := offset_word hn
  unfold before signPhase Buffer.after Hierarchy.stage
  parameter_code

theorem hn : Word full Dimensions.n := Word.arg 1 Dimensions.n_poly
theorem hm : Word full Dimensions.m := Word.arg 0 Dimensions.m_poly
theorem hb : Word full Dimensions.b := Word.arg 2 Dimensions.b_poly

theorem hierarchy : Compiler.Params full Dimensions.n Dimensions.m Dimensions.b
    (fun _ => Finset.univ) :=
  ⟨hn,hm,by simpa only [Fintype.card_coe,Finset.card_univ,Fintype.card_fin] using hm,
    hb,fun d => lt_of_lt_of_le (by decide : 0 < 2) d.hn⟩

theorem controller : Inputs full Dimensions.n Dimensions.m (fun d => d.b+1)
    (fun d => offset d.n) := ⟨hn,hm,hb.succ,offset_word hn⟩

theorem scratch : Word full (fun d => Family.scratch d.n d.m d.b) := by
  have rows := hierarchy.rows_word
  have n := hn
  have m := hm
  have b := hb
  simp only [Family.scratch,Family.rows,Owners.ceiling,Owners.limit,Owners.columns,
    Owners.start,Owners.capacity,Owners.table,Owners.fields,COO.columns,Fintype.card_fin]
  parameter_arith

theorem pack : Template full (fun d => packRows d.n d.m (d.b+1)
    (Family.rows d.n d.m d.b) (Family.scratch d.n d.m d.b) (offset d.n+d.n)) := by
  have rows : Word full (fun d => Family.rows d.n d.m d.b) := hierarchy.rows_word
  have n := hn
  have m := hm
  have b := hb
  have q := scratch
  have addr := offset_word hn
  unfold packRows loadRows Owners.install Owners.header Owners.table Owners.fields COO.columns
  parameter_code <;> parameter_arith

theorem install_template :
    Template full (fun d => Family.installAt d.n d.m d.b (offset d.n)) := by
  have choose := Owners.choose_template hn hm hb.succ controller.region
  have first := Pricing.first_template hn hm hb.succ controller.region
  have setup := controller.prepare_code
  have send := controller.submit_code
  have build := hierarchy.builder_code
  have rows := pack
  simp only [Family.installAt,finishUsing,Traversal.resumeRows,Fintype.card_fin]
  parameter_code

theorem after_uniform : Uniform full (fun d => after d.n d.m d.b) := by
  simp only [after,Fintype.card_fin]
  exact .seq (.cpu install_template) controller.play_uniform

end UniformCut.RAM.Fixed

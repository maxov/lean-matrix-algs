import Applications.Cut.Uniform.Reference.Hierarchy
import Computation.Random.Online.Extend

/-! Charge preprocessing, hierarchy construction, test selection, pricing
and the first solver request to one clock. Use the same partitions and original input in the mathematical
numerical controller, counting any failed execution at full loss. -/
noncomputable section
namespace UniformCut.RAM.Hierarchy
open GraphAlgorithms Work Sides RAMLib.Online.Flat
variable {n m : ℕ} (G : GraphAlgorithms.Graph n m)
local notation "vs" => List.finRange n
local notation "es" => List.finRange m

set_option exponentiation.threshold 1024 in
theorem deadline_le {H : Congestion.Network (Fin n) (Fin m)} (hn : 2 ≤ n)
    (density : m ≤ n^2) (input : H.Input (hierarchyDepth n)) :
    deadline H ≤ (n+m)*bits n^onlineExponent := by
  have h := bits_two hn
  have time := (online_budget hn input).2.2.2
  let A := (n+m)*bits n^817
  have depth : H.autoBits ≤ 13*bits n :=
    input.autoBits_le.trans (by unfold hierarchyDepth; omega)
  have cost : 1 + preprocessTime n m + finishTime n m (H.autoBits+1) ≤ A := by
    calc
      _ ≤ (n+m)*(32768*bits n) := by
        have v := Nat.mul_le_mul hn h
        have bn : bits n ≤ n * bits n := Nat.le_mul_of_pos_left _ (by omega)
        have nv : n ≤ n * bits n := Nat.le_mul_of_pos_right n (by omega)
        have e := Nat.mul_le_mul_left m h
        have a := Nat.mul_le_mul_left n (show H.autoBits+1 ≤ 14*bits n by omega)
        have b := Nat.mul_le_mul_left m (show H.autoBits+1+1 ≤ 15*bits n by omega)
        have prep := preprocessTime_le hn density
        unfold finishTime Assembly.time setupTime SparseTests.Pricing.firstTime SparseTests.Pricing.cost
          SparseTests.Pricing.time SparseTests.Owners.chooseTime SparseTests.Owners.budget Routing.Partitions.packTime SparseTests.Owners.fields MatrixAlgorithms.COO.columns
        rw [mul_add m 1,mul_one,← mul_assoc m 2,mul_comm m 2,mul_assoc 2 m]
        rw [mul_comm (H.autoBits+1) n,mul_left_comm (n+m) 32768,add_mul]
        rw [mul_left_comm n 14] at a
        rw [mul_left_comm m 15] at b
        rw [mul_add m (H.autoBits+1) 1,mul_one] at b ⊢
        rw [mul_assoc 512,add_mul] at prep
        omega
      _ ≤ A := by
        apply Nat.mul_le_mul_left
        calc
          _ ≤ bits n^15 * bits n := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 15)
          _ ≤ _ := (pow_succ (bits n) 15).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide))
  rw [deadline,Fintype.card_fin,Fintype.card_fin,add_right_comm _ H.approximatorTime]
  refine (Nat.add_le_add cost time).trans ?_
  change A+A ≤ _
  rw [← Nat.mul_two]
  exact (Nat.mul_le_mul_left A h).trans (by
    unfold A
    rw [mul_assoc,← pow_succ]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide)))

section
open RAMLib RAMLib.Online Cslib
open GraphAlgorithms.Congestion.Network (start25)
variable {G} {t : ℝ} {F : Side ℝ (List.finRange n)}
    {cert : Clipping.Certificate (List.finRange n) (List.finRange m) G.src G.dst G.weight t F}
    {edges : ∀ e, G.src e ≠ G.dst e} {hn : 2 ≤ n} {conn : Network.Connected (List.finRange m) G.src G.dst}
local notation "net" => roundedNetwork G.src G.dst cert

/-- Replace the halt after the first solver request by a verified continuation.
The continuation runs on the actual board, with the original bit source.
Its deadline includes the new halt. A bad hierarchy is charged only once. -/
theorem Contract.continueWith {post : Flat.Block 25} {goal : Exit 25 → Prop} {T cap : ℕ} {δ : ℝ}
    (setup : Contract G cert edges hn conn)
    (fit : ((code net).seq post).size < 2^(source net).width)
    (time : deadline net + T ≤ cap)
    (nn : 0 ≤ δ) (small : δ ≤ 3*((n:ℝ)^5)⁻¹)
    (done : ∀ y, Output G cert edges hn conn y →
      GenericRAM.Algebraic.real.validMove (source net).width y.1 = true →
      Bound (step (source net) (((code net).seq post).program 8)) (failureScore goal)
        ((code net).size,y.2) (deadline net+T) T δ) :
    let prog := ((code net).seq post).program 8
    let x := (0,start25 G.network.rawCells)
    let clock := deadline net + T
    let z := Online.run (step (source net) prog) clock x
    GenericRAM.Algebraic.InputFits (source net).width G.network.rawCells ∧
      clock ≤ cap ∧ Workspace (source net) prog x clock (clock+9) ∧
      OracleComp.QueriesSatisfy (· = 1) z ∧
      z.expectReal (fun a => a.result.elim 1 (fun y => Random.miss (goal y))) ≤ ((n:ℝ)^3)⁻¹ := by
  let prog := ((code net).seq post).program 8
  let x := (0,start25 G.network.rawCells)
  refine ⟨setup.1,time,workspace ..,allowed (step (source net) prog) (deadline net+T) x,?_⟩
  have place := (Placed.top (s := source net) ((code net).seq post) 8 fit).left
  have bound := place.extend (x := x) 8 (Output G cert edges hn conn)
    (v := failureScore goal) rfl nn done (deadline net) (deadline net+T) le_rfl le_rfl
  rw [failureScore_cost,failureScore_cost] at bound
  exact bound.trans ((add_le_add setup.2.2.2.2 small).trans (setup_risk hn net))

end

theorem numerical (hn : 2 ≤ n) (edges : ∀ e, G.src e ≠ G.dst e)
    (pos : ∀ e, 0 < G.weight e) (connected : ∀ S, Cut.Valid S → 0 < Cut.capacity G S)
    (density : m ≤ n^2) :
    ∃ (t : ℝ) (F : Side ℝ vs) (cert : Clipping.Certificate vs es G.src G.dst G.weight t F),
      let H := roundedNetwork G.src G.dst cert
      let conn := (connected_iff G edges pos).mpr connected
      Contract G cert edges hn conn ∧ deadline H ≤ (n+m)*bits n^onlineExponent ∧
      ∃ loss : Exit 25 → ℝ,
        (∀ y, Output G cert edges hn conn y → Result G cert edges hn conn y (loss y)) ∧
        (∀ y, ¬ Output G cert edges hn conn y → loss y = 1) ∧
        (run G H).expectReal (fun a => a.result.elim 1 loss) ≤ ((n:ℝ)^3)⁻¹ := by
  have conn := (connected_iff G edges pos).mpr connected
  obtain ⟨t,F,cert,ok⟩ := build G hn edges pos conn density
  let H := roundedNetwork G.src G.dst cert
  have input := rounded_depth G hn edges cert
  refine ⟨t,F,cert,ok,deadline_le hn density input,?_⟩
  exact numerical_from hn H (P := Output G cert edges hn conn) (z := run G H) ok.2.2.2.2
    (Result G cert edges hn conn) (fun _ h => h)

end UniformCut.RAM.Hierarchy

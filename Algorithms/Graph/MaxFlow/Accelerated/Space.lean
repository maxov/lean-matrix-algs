import Algorithms.Graph.MaxFlow.Accelerated.Complexity
import Computation.Random.Online.WordRequestSpace

/-! Peak changed cells including partial sampler requests. For either
fixed maximum-flow program the width bound caps storage independently of
the tolerance, even on paths outside the good hierarchy event. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow
open RAMLib RAMLib.Online
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    {G : Network V E} {r w T D : ℕ} {code : Flat.Program r} {u v : V} {ε : ℝ}

omit [DecidableEq V] in
theorem address_bound (limit : w ≤ D*bits G) :
    2^w ≤ (512*(Fintype.card V+Fintype.card E+spread G+2)^3)^D := by
  let x := Fintype.card V+Fintype.card E+spread G+2
  have e : x ≠ 0 := by unfold x; omega
  calc
    _ ≤ 2^(D*bits G) := Nat.pow_le_pow_right (by decide) limit
    _ = (512*(2^x.log2)^3)^D := by
      rw [Nat.mul_comm D,pow_mul,show bits G = 9+x.log2*3 by
        change 3*(x.log2+1)+6 = _
        omega,pow_add,pow_mul]
      rfl
    _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.log2_self_le e) 3)) _

omit [DecidableEq V] in
theorem Fixed.CorrectFor.peak {goal : Flat.Exit r → Prop}
    (h : Fixed.CorrectFor code w T G u v ε goal) :
    ∃ wide : 2^1 < 2^w, Workspace (signSource w wide) code
      (0,Fixed.start r (encoded G u v ε)) T (min T (2^w)+1) := by
  obtain ⟨wide,_⟩ := h
  exact ⟨wide,workspace_word wide code _ T⟩

theorem Fixed.Correct.peak (h : Fixed.Correct code w T G u v ε) :
    ∃ wide : 2^1 < 2^w, Workspace (signSource w wide) code
      (0,Fixed.start r (encoded G u v ε)) T (min T (2^w)+1) :=
  Fixed.CorrectFor.peak h

namespace BoxSimplex.Accelerated

/-- All random paths use at most one private word, plus the smaller of
the instruction deadline and the set of addressable cells. -/
theorem Correct.peak (h : Correct code w T G u v ε) :
    ∃ wide : 2^1 < 2^w, Workspace (signSource w wide) code
      (0,Fixed.start r (encoded G u v ε)) T (min T (2^w)+1) :=
  Fixed.CorrectFor.peak h

/-- The main memory bound can include all input cells. The input has
three arrays, four graph header cells, two terminals and a tolerance.
The single private word in `Correct.peak` is additional. -/
theorem Correct.live_cells (h : Correct code w T G u v ε) :
    ∃ wide : 2^1 < 2^w, ∀ j ≤ T, ∀ y,
      Relation.RelatesInSteps (Flat.Move (signSource w wide) code)
        (0,Fixed.start r (encoded G u v ε)) y j →
      ∃ W : Finset ℕ, W.card ≤ min (3*Fintype.card E+7+j) (2^w) ∧
        ∀ a ∉ W, 3*Fintype.card E+7 ≤ a ∧ y.2.mem a = .inl 0 := by
  obtain ⟨wide,_,fit,_⟩ := h
  refine ⟨wide,?_⟩
  intro j _ y path
  have len : (encoded G u v ε).length = 3*Fintype.card E+7 := by
    rw [encoded,List.length_append,rawCells_length,query_length]
    unfold MatrixAlgorithms.COO.width MatrixAlgorithms.COO.height
      MatrixAlgorithms.COO.weights MatrixAlgorithms.COO.columns
    omega
  rw [← len]
  exact Flat.live_cells fit.1 (fun a ha => List.getD_eq_default _ _ ha) path

/-- The executable guarantees of `near_linear` with a second storage
bound polynomial in graph size and spread, uniform in accuracy. -/
theorem peak_bound : ∃ (r : ℕ) (code : Flat.Program r) (D i : ℕ),
    ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (G : Network V E), ∃ w ≤ D*MaxFlow.bits G,
    ∀ (u v : V) (ε : ℝ), u ≠ v → 0 < ε → ε ≤ 1 →
    let n := Fintype.card V
    let m := Fintype.card E
    let k := Fintype.card ↥(live G.cap)
    let y := Setup.inverse ε
    ∃ T, Correct code w T G u v ε ∧
      1/ε ≤ y ∧ (y : ℝ) < 2/ε ∧
      T+9 ≤ deadline i n m k (MaxFlow.bits G) y ∧
      signCount G.autoBits n ≤ 6193152*(MaxFlow.bits G)^4*n ∧
      ∃ wide : 2^1 < 2^w, Workspace (signSource w wide) code
        (0,Fixed.start r (encoded G u v ε)) T (min T ((512*(n+m+spread G+2)^3)^D)+1) := by
  obtain ⟨r,code,D,i,run⟩ := near_linear
  refine ⟨r,code,D,i,?_⟩
  intro V E _ _ _ _ G
  obtain ⟨w,limit,ok⟩ := run G
  refine ⟨w,limit,?_⟩
  intro u v ε ne pos hi
  obtain ⟨T,h,low,high,work,coins⟩ := ok u v ε ne pos hi
  obtain ⟨wide,a,b,bound,main,priv⟩ := h.peak
  exact ⟨T,h,low,high,work,coins,wide,a,b,bound.trans
    (Nat.add_le_add_right (min_le_min le_rfl (address_bound limit)) _),main,priv⟩

end BoxSimplex.Accelerated
end GraphAlgorithms.Congestion.Network.MaxFlow

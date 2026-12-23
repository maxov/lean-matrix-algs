import Applications.Discrepancy.Projection.Theory.RealRows
import Applications.Discrepancy.Projection.Theory.ColumnScan

/-!
# A certified scan in prescribed coordinate orders

The row and column enumerations specify the order for the rational algorithm.
The returned certificate records its actual index, its count of tested columns
and the normalized rational output. The kernel, scale and quadratic estimates
are transported back to the original real coordinates.
-/
namespace MatrixDiscrepancy.RationalProjector
open Matrix RowSelect

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The direction comes from the first acceptable column found by the
executable scan. Its zero-based index plus one is the exact test count. -/
def Scanned (e : Fin (Fintype.card ι) ≃ ι) (f : Fin (Fintype.card κ) ≃ κ)
    (J : Matrix ι κ ℝ) (d : κ → ℝ) (E : Matrix κ κ ℝ) (u : κ → ℝ) : Prop :=
  ProjectedDirection (J.submatrix e f) (d ∘ f) (u ∘ f) ∧
    ∃ (A : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card κ)) ℚ)
      (b : Fin (Fintype.card κ) → ℚ)
      (R : Matrix (Fin (Fintype.card κ)) (Fin (Fintype.card κ)) ℚ)
      (i : Fin (Fintype.card κ)) (v : Fin (Fintype.card κ) → ℚ),
      A.map (Rat.castHom ℝ) = J.submatrix e f ∧
      (∀ j, (b j : ℝ) = (d ∘ f) j) ∧
      R.map (Rat.castHom ℝ) = E.submatrix f f ∧
      scanColumns A b R = (some (i,v), i.val + 1) ∧ i.val + 1 ≤ Fintype.card κ ∧
      (∀ j, (v j : ℝ) = (u ∘ f) j)

/-- Each lift can be evaluated in the specified order. The same rational
direction satisfies the estimates after undoing the column permutation. -/
theorem real_scan (e : Fin (Fintype.card ι) ≃ ι) (f : Fin (Fintype.card κ) ≃ κ)
    (J : Matrix ι κ ℝ) (d : κ → ℝ)
    (hJ : ∀ i j, ∃ q : ℚ, (q : ℝ) = J i j)
    (hD : ∀ i, ∃ q : ℚ, (q : ℝ) = d i)
    (hd : ∀ i, 0 < d i) (N : ℕ) (hn : 0 < N)
    (hrow : Fintype.card ι ≤ N) (hcol : Fintype.card κ = 2 * N)
    (E : Matrix κ κ ℝ) (hR : ∀ i j, ∃ q : ℚ, (q : ℝ) = E i j)
    (hE : E.PosSemidef) (hdiag : ∀ i, E i i ≤ d i / 64) :
    ∃ u : κ → ℝ, Scanned e f J d E u ∧
      (∀ i, ∃ q : ℚ, (q : ℝ) = u i) ∧
      (∀ i, |u i| ≤ 1) ∧ (∃ i, |u i| = 1) ∧ J *ᵥ u = 0 ∧
      0 < ∑ i, d i * u i ^ 2 ∧ u ⬝ᵥ (E *ᵥ u) ≤ (∑ i, d i * u i ^ 2) / 32 := by
  choose a ha using hJ
  choose l hl using hD
  choose g hg using hR
  let A := Matrix.of fun i j => a (e i) (f j)
  let b := l ∘ f
  let R := Matrix.of fun i j => g (f i) (f j)
  have hA : A.map (Rat.castHom ℝ) = J.submatrix e f :=
    Matrix.ext fun i j => ha (e i) (f j)
  have hb (j) : (b j : ℝ) = (d ∘ f) j := hl (f j)
  have hR' : R.map (Rat.castHom ℝ) = E.submatrix f f :=
    Matrix.ext fun i j => hg (f i) (f j)
  have hpos (j) : 0 < b j := Rat.cast_pos.mp (by rw [hb]; exact hd _)
  have hbound (j) : R j j ≤ b j / 64 := by
    have he : (R j j : ℝ) ≤ (b j : ℝ) / 64 := by
      rw [hb, show (R j j : ℝ) = E (f j) (f j) from hg _ _]
      exact hdiag _
    exact_mod_cast he
  obtain ⟨i,hs,hcount,_,hv,_,_,_,hbox,⟨j,hunit⟩,hk,hp,hcost⟩ :=
    scanColumns_spec A b R hpos N hn hrow hcol (hR'.symm ▸ hE.submatrix f) hbound
  obtain ⟨hi,hsp,_⟩ := select_spec A
  let v := normalize ((proj (restrictRows A (select A).1) b).col i)
  let v' := (Rat.castHom ℝ) ∘ v
  let u := v' ∘ f.symm
  have hu (k) : (v k : ℝ) = (u ∘ f) k := by
    simp only [u, Function.comp_apply, Equiv.symm_apply_apply]
    rfl
  have hw : (weight b v : ℝ) = ∑ k, d k * u k ^ 2 := by
    rw [← Equiv.sum_comp f (fun k => d k * u k ^ 2)]
    simp only [weight, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, hb, hu, Function.comp_apply]
  refine ⟨u, ⟨⟨A,b,(select A).1,i,hA,hb,hi,hsp,hv,hu⟩,
    ⟨A,b,R,i,v,hA,hb,hR',hs,hcount,hu⟩⟩, fun k => ⟨v (f.symm k),rfl⟩,
    ?_, ⟨f j,?_⟩, ?_, ?_, ?_⟩
  · intro k
    change |(v (f.symm k) : ℝ)| ≤ 1
    exact_mod_cast (show |v (f.symm k)| ≤ 1 from hbox _)
  · change |(u ∘ f) j| = 1
    rw [← hu]
    exact_mod_cast (show |v j| = 1 from hunit)
  · have hk' : J.submatrix e f *ᵥ v' = 0 := by
      rw [← hA]
      funext k
      rw [show v' = (Rat.castHom ℝ) ∘ v from rfl, ← RingHom.map_mulVec,
        show A *ᵥ v = 0 from hk, Pi.zero_apply, Pi.zero_apply, map_zero]
    rw [Matrix.submatrix_mulVec_equiv] at hk'
    funext k
    simpa only [Function.comp_apply, Equiv.apply_symm_apply, Pi.zero_apply] using
      congrFun hk' (e.symm k)
  · rw [← hw]
    exact Rat.cast_pos.mpr hp
  · have hscalar : ((v ⬝ᵥ (R *ᵥ v) : ℚ) : ℝ) = u ⬝ᵥ (E *ᵥ u) := by
      have hmul : (Rat.castHom ℝ) ∘ (R *ᵥ v) = (E *ᵥ u) ∘ f := by
        have eq : (Rat.castHom ℝ) ∘ (R *ᵥ v) = R.map (Rat.castHom ℝ) *ᵥ v' :=
          funext (RingHom.map_mulVec _ _ _)
        rw [eq,hR',Matrix.submatrix_mulVec_equiv]
      change Rat.castHom ℝ (v ⬝ᵥ (R *ᵥ v)) = _
      rw [RingHom.map_dotProduct, hmul, show (Rat.castHom ℝ) ∘ v = u ∘ f from funext hu,
        comp_equiv_dotProduct_comp_equiv]
    rw [← hw, ← hscalar]
    exact_mod_cast (show v ⬝ᵥ (R *ᵥ v) ≤ weight b v / 32 from hcost)

end MatrixDiscrepancy.RationalProjector

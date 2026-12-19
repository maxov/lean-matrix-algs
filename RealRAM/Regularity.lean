import RealRAM.Inverse

/-! A checked dense inverse. Multiply the pivot column's diagonal entry
into a running product in bank 6. If a pivot vanishes, total division
allows the loop to continue and the product stays zero. -/
namespace RealRAM.Dense
noncomputable section
open Matrix

variable {n : ℕ} {A : Mat n n} {b : Vec n}

private def checkedStage := stage ;;
  Cmd.store 6 (.lit 0) (.mul (.load 6 (.lit 0)) (.load 3 idx))

private def checked (A : Mat n n) (b : Vec n) (k : ℕ) : Assertion := fun s =>
  Input A b s ∧ ∃ X, Holds 2 (flat X) s ∧
    (s.real 6 0 ≠ 0 → Reduced A X k) ∧ (IsUnit A.det → s.real 6 0 ≠ 0)

private theorem checkedStage_spec (k : Fin n) :
    Triple checkedStage (checked A b k.val) (checked A b (k.val+1))
      (stageTime n + 7) [k.val] := by
  apply liftTriple
  rintro s ⟨h,X,hx,good,unit⟩
  apply (stage_effect k h hx).bind
  rintro t ⟨ht,hy,hv,hkeep⟩ v he
  subst v
  let z := t.real 6 0 * t.real 3 k
  have f := (Frame.refl 6 t).write 0 z
  refine ⟨⟨ht.keep f (by decide) (by decide), _, f.keep (by decide) hy, ?_⟩, le_rfl⟩
  change ((t.write 6 0 z).real 6 0 ≠ 0 → _) ∧ (_ → (t.write 6 0 z).real 6 0 ≠ 0)
  rw [read_write, if_pos rfl]
  unfold z
  rw [hkeep, hv k]
  constructor
  · intro hp
    exact reduce_step_of_ne_zero k (good (left_ne_zero_of_mul hp)) (right_ne_zero_of_mul hp)
  · intro inv
    exact mul_ne_zero (unit inv) (pivot inv k (good (unit inv)))

/-- Bank 6 gets a zero/one success flag. The inverse in bank 2 is valid
only on success. The program works for an empty matrix. -/
def checkedInverse := trans 1 2 ;; Cmd.store 6 (.lit 0) .one ;;
  Cmd.loop (header 0) checkedStage ;;
  Cmd.store 6 (.lit 0) (.div (.load 6 (.lit 0)) (.load 6 (.lit 0)))

def checkedTime (n : ℕ) :=
  (6 + n*n*17) + (3 + ((3 + n * (stageTime n + 7 + 2)) + 7))

theorem checkedInverse_spec (A : Mat n n) (b : Vec n) :
    Triple checkedInverse (Input A b) (fun t => Input A b t ∧
      t.real 6 0 = (if A.det = 0 then 0 else 1) ∧
      (IsUnit A.det → Holds 2 (flat A⁻¹) t)) (checkedTime n) := by
  apply liftTriple
  intro s h
  apply (trans_spec 1 2 A h.rows h.cols (by decide) h.mat).bind
  rintro u ⟨f,hx⟩
  have init : Triple (.store 6 (.lit 0) .one) (· = u) (checked A b 0) 3 := by
    intro t he
    subst t
    have g := (Frame.refl 6 u).write 0 1
    refine ⟨⟨(h.keep f (by decide) (by decide)).keep g (by decide) (by decide),
      _, g.keep (by decide) hx, fun _ => start A, fun _ => ?_⟩, le_rfl⟩
    change (u.write 6 0 1).real 6 0 ≠ 0
    simp
  apply init.seq
  apply (Triple.loop_const (header 0) n (checked A b) (stageTime n + 7)
    (P := checked A b 0) (e := []) (p := checkedStage)
    (fun _ h => ⟨h.1.rows, h⟩) (fun i hi => checkedStage_spec ⟨i,hi⟩)).bind
  rintro t ⟨ht,X,hx,good,unit⟩ v he
  subst v
  let z := t.real 6 0 / t.real 6 0
  have g := (Frame.refl 6 t).write 0 z
  refine ⟨⟨ht.keep g (by decide) (by decide), ?_, fun inv => ?_⟩, le_rfl⟩
  · change (t.write 6 0 z).real 6 0 = _
    rw [read_write, if_pos rfl]
    by_cases hp : t.real 6 0 = 0
    · have hz : A.det = 0 := by
        by_contra hn
        exact unit (isUnit_iff_ne_zero.mpr hn) hp
      simp [z, hp, hz]
    · simp [z, hp, (good hp).isUnit.ne_zero]
  · rw [finish inv (good (unit inv))] at hx
    exact g.keep (by decide) hx

theorem checkedTime_eq (n : ℕ) : checkedTime n = 19 + 30*n + 22*n^2 + 75*n^3 := by
  have h := inv_polynomial n
  unfold invTime at h
  unfold checkedTime
  rw [show 19 + 30*n + 22*n^2 + 75*n^3 = (9 + 23*n + 22*n^2 + 75*n^3) + 10 + 7*n by ring, ← h]
  ring

/-- Form A Aᵀ from a rectangular matrix in bank 7. Set up the two
additional dimensions in the header and return the flag in bank 6. -/
def gramCheck := trans 7 8 ;;
  Cmd.storeNat 0 (.lit 2) (header 0) ;;
  rowSum outputs (header 1) 1 (mmTerm 7 8) ;;
  Cmd.storeNat 0 (.lit 1) (header 0) ;;
  checkedInverse

def gramTime (m d : ℕ) :=
  48 + 17*d*m + 30*m + 27*m^2 + 46*m^2*d + 75*m^3

theorem gramCheck_spec {m d : ℕ} (M : Mat m d) :
    Triple gramCheck (fun s => s.nat 0 0 = m ∧ s.nat 0 1 = d ∧ Holds 7 (flat M) s)
      (fun t => t.real 6 0 = if (M * Mᵀ).det = 0 then 0 else 1) (gramTime m d) := by
  have time : gramTime m d = (6 + d*m*17) +
      (4 + (rowTime outputs (header 1) (m*m) d (mmTerm 7 8) + (4 + checkedTime m))) := by
    rw [checkedTime_eq]
    change gramTime m d = (6 + d*m*17) +
      (4 + ((6 + m*m*5 + (9 + m*m*d*46)) + (4 + _)))
    unfold gramTime
    ring
  rw [time]
  apply liftTriple
  rintro s ⟨hm,hd,hM⟩
  apply (trans_spec 7 8 M hm hd (by decide) hM).bind
  rintro u ⟨f,ht⟩
  let v := u.writeNat 0 2 m
  have setup : Triple (.storeNat 0 (.lit 2) (header 0)) (· = u) (· = v) 4 := by
    intro t he
    subst t
    refine ⟨?_, le_rfl⟩
    change u.writeNat 0 2 (u.nat 0 0) = v
    rw [f.nat, hm]
  apply setup.seq
  have vr : v.nat 0 0 = m := by simp [v, Mem.writeNat, f.nat, hm]
  have vc : v.nat 0 1 = d := by simp [v, Mem.writeNat, f.nat, hd]
  have vo : v.nat 0 2 = m := by simp [v, Mem.writeNat]
  apply (mul_spec 7 8 1 M Mᵀ vr vc vo (by decide) (by decide)
    (f.keep (by decide) hM) ht).bind
  rintro t ⟨g,hg⟩
  let b : Vec m := fun i => t.real 5 i
  have square : Triple (.storeNat 0 (.lit 1) (header 0)) (· = t) (Input (M*Mᵀ) b) 4 := by
    intro w he
    subst w
    refine ⟨?_, le_rfl⟩
    change Input _ _ (t.writeNat 0 1 (t.nat 0 0))
    exact ⟨by simp [Mem.writeNat, g.nat, vr], by simp [Mem.writeNat, g.nat, vr],
      hg, fun _ => rfl⟩
  exact square.seq ((checkedInverse_spec _ b).post fun _ h => h.2.1)

end
end RealRAM.Dense

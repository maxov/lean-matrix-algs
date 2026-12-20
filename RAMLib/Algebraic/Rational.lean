module
public import RAMLib.Algebraic.RationalStep
public import CslibFrontier.Computability.GenericRAM.Function

/-! Transport the input, returned slice and exact cost. No certificate
of a fitting representation is discarded when changing the field. -/
@[expose] public section
namespace RAMLib.Algebraic.Rational
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
noncomputable section

variable {r w : ℕ}

variable {p : Program real r} {input output : List (ℕ ⊕ ℚ)} {n : ℕ}

theorem init (l : List (ℕ ⊕ ℚ)) : state (r := r) (.initList (.inl 0) l) =
    State.initList (M := real) (r := r) (.inl 0) (l.map value) := by
  ext i
  · rfl
  · rfl
  · change value (l.getD i (.inl 0)) = (l.map value).getD i (.inl 0)
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
    cases l[i]? <;> rfl

theorem inputFits : InputFits w (input.map value) ↔ InputFits w input := by
  simp only [InputFits,List.length_map,List.forall_mem_map,fits]

private theorem readable (i : ℕ) :
    (∃ v : ℕ ⊕ ℝ, address w v = some i) ↔ (∃ v : ℕ ⊕ ℚ, address w v = some i) := by
  constructor <;> rintro (⟨v|v,h⟩)
  all_goals first | exact ⟨.inl v,h⟩ | contradiction

theorem slice_iff :
    ExecutesSlice w p (.initList (.inl 0) (input.map value)) (output.map value) n ↔
      ExecutesSlice w (p.map lower) (.initList (.inl 0) input) output n := by
  rw [← init]
  constructor
  · rintro ⟨t,m,v,ptr,run,stop,rfl,hp,contents,ok⟩
    obtain ⟨u,steps,rfl⟩ := reflect run
    cases v with
    | inr => contradiction
    | inl j =>
      refine ⟨u,m,.inl j,ptr,steps,(halt (v := .inl j)).mp stop,rfl,hp,?_,?_⟩
      · intro i hi
        have h := contents i (by simpa)
        rw [List.getElem_map] at h
        exact injective h
      · intro i hi
        obtain ⟨v,a⟩ := ok i (by simpa)
        rw [List.getElem_map] at v
        exact ⟨(fits _).symm.trans v,readable _ |>.mp a⟩
  · rintro ⟨t,m,v,ptr,run,stop,rfl,hp,contents,ok⟩
    refine ⟨state t,m,value v,ptr,runs run,halt.mpr stop,rfl,(addr v).trans hp,?_,?_⟩
    · intro i hi
      rw [List.getElem_map]
      exact congrArg value (contents i (by simpa using hi))
    · intro i hi
      rw [List.getElem_map]
      obtain ⟨v,a⟩ := ok i (by simpa using hi)
      exact ⟨(fits _).trans v,readable _ |>.mpr a⟩

abbrev scalar : ValueEncoding (ordered ℚ) ℚ := encField
abbrev vector : ValueEncoding (ordered ℚ) (List ℚ) := encList encField

theorem vector_cast (x : Fin n → ℚ) :
    (encList encReal).encode (List.ofFn (fun i => (x i : ℝ))) =
      (vector.encode (List.ofFn x)).map value := by
  have cells {K : Type} [Field K] [LinearOrder K] (a : Fin n → K) :
      (encList (less := fun x y : K => some (decide (x < y))) encField).encode (List.ofFn a) =
        .inl n :: List.ofFn (fun i => Sum.inr (α := ℕ) (a i)) := by
    have h : (encField (less := fun x y : K => some (decide (x < y)))).encode =
        (fun x => [Sum.inr (α := ℕ) x]) := funext fun x => encField_encode x
    simp only [encList_encode,List.length_ofFn,h,← List.map_eq_flatMap,List.map_ofFn,
      Function.comp_def]
  rw [cells,cells,List.map_cons,List.map_ofFn]
  rfl

variable {α β γ δ : Type*}
  {A : ValueEncoding (ordered ℚ) α} {B : ValueEncoding (ordered ℚ) β}
  {C : ValueEncoding real γ} {D : ValueEncoding real δ}
  {size : γ → ℕ} {T : ℕ → ℕ} {valid : γ → Prop} {R : γ → δ → Prop}

/-- Specialize a real search theorem to rational data, retaining one
witness for every width. Every allowed answer on the embedded inputs
must admit an output representation over ℚ. -/
theorem specialize (u : α → γ) {S : α → β → Prop}
    (input : ∀ x, C.encode (u x) = (A.encode x).map value)
    (output : ∀ x y, valid (u x) → R (u x) y → ∃ z, S x z ∧ D.encode y = (B.encode z).map value)
    (work : UniformSearchComputableInOLogWord C D valid R size T) :
    UniformSearchComputableInOLogWord A B (valid ∘ u) S (size ∘ u) T := by
  obtain ⟨k,hk,time,⟨r,p,run⟩,c,n,hc,bound⟩ := work
  refine ⟨k,hk,fun x => time (u x),⟨r,p.map lower,?_⟩,c,n,hc,?_⟩
  · intro x hx
    obtain ⟨⟨w,hw,fit⟩,y,hy,steps⟩ := run _ hx
    obtain ⟨z,hz,eq⟩ := output x y hx hy
    rw [input,inputFits] at fit
    refine ⟨⟨w,hw,fit⟩,z,hz,?_⟩
    intro a wide fits
    obtain ⟨j,h,le⟩ := steps a wide (by rwa [input,inputFits])
    rw [input,eq,slice_iff] at h
    exact ⟨j,h,le⟩
  · exact fun x w hx hn hw hf => bound (u x) w hx hn hw (by rwa [input,inputFits])

theorem function (u : α → γ) {f : γ → δ} {g : α → β}
    (input : ∀ x, C.encode (u x) = (A.encode x).map value)
    (output : ∀ x, D.encode (f (u x)) = (B.encode (g x)).map value)
    (work : UniformComputableInOLogWord C D f size T) :
    UniformComputableInOLogWord A B g (size ∘ u) T :=
  specialize (S := fun a b => b = g a) u input
    (fun x y _ h => ⟨_,rfl,by rw [show y = f (u x) from h,output]⟩) work

end
end RAMLib.Algebraic.Rational
end

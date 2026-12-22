import Algorithms.Matrix.Sparse.Theory.Stream
import Algorithms.Matrix.Sparse.Theory.Reindex
import Algorithms.Matrix.Sparse.Encoding

/-! Convert a sparse stream to three physical arrays. The caller's
numbering need only agree on the retained rows and columns. -/
noncomputable section
namespace MatrixAlgorithms.COO
open Finset RAMLib RAMLib.Algebraic Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V W : Type} [DecidableEq V] [DecidableEq W] {A : Finset V} {B : Finset W}
    {m n : ℕ} {xs ys : List (V × W × ℝ)}

theorem ofStream_perm (h : xs.Perm ys) :
    (ofStream A B xs).matrix = (ofStream A B ys).matrix := by
  ext i j
  obtain ⟨u,rfl⟩ := A.equivFin.surjective i
  obtain ⟨v,rfl⟩ := B.equivFin.surjective j
  rw [ofStream_entry,ofStream_entry]
  exact (h.map _).sum_eq

def numbered (row : V → ℕ) (col : W → ℕ) (xs : List (V × W × ℝ)) :=
  (xs.map (fun v => row v.1),xs.map (fun v => col v.2.1),xs.map (fun v => v.2.2))

omit [DecidableEq V] [DecidableEq W] in
theorem numbered_cells (row : V → ℕ) (col : W → ℕ) (xs : List (V × W × ℝ)) :
    triplesEnc.encode (numbered row col xs) =
      (.inl xs.length :: xs.map (fun x => .inl (row x.1))) ++
      (.inl xs.length :: xs.map (fun x => .inl (col x.2.1))) ++
      (.inl xs.length :: xs.map (fun x => .inr x.2.2)) := by
  let t := numbered row col xs
  change indexEnc.encode t.1 ++ (indexEnc.encode t.2.1 ++ vectorEnc.encode t.2.2) = _
  have hw : (encWord (less := fun a b : ℝ => some (decide (a < b)))).encode =
      (fun i => [Sum.inl (β := ℝ) i]) := funext fun i => encWord_encode i
  have hr : (encReal).encode = (fun i => [Sum.inr (α := ℕ) i]) := by rfl
  simp only [t,numbered,indexEnc,vectorEnc,encList_encode,hw,hr,← List.map_eq_flatMap,
    List.map_map,Function.comp_def,List.length_map,List.append_assoc]

omit [DecidableEq V] [DecidableEq W] in
theorem numbered_length (row : V → ℕ) (col : W → ℕ) (xs : List (V × W × ℝ)) :
    (triplesEnc.encode (numbered row col xs)).length = 3*xs.length+3 := by
  rw [numbered_cells]
  simp only [List.length_append,List.length_cons,List.length_map]
  omega

theorem ofStream_numbered (e : Fin m ≃ Fin A.card) (f : Fin n ≃ Fin B.card)
    (row : V → ℕ) (col : W → ℕ)
    (hr : ∀ v : A, row v = (e.symm (A.equivFin v)).val)
    (hc : ∀ v : B, col v = (f.symm (B.equivFin v)).val)
    (inside : ∀ x ∈ xs, x.1 ∈ A ∧ x.2.1 ∈ B) :
    ((ofStream A B xs).reindex e f).triples = numbered row col xs := by
  have eq : restrictStream A B xs = xs :=
    List.filter_eq_self.mpr (fun v hv => decide_eq_true (inside v hv))
  conv_rhs => rw [← eq]
  unfold numbered triples indices
  conv_rhs => rw [← List.ofFn_get (restrictStream A B xs)]
  simp only [List.map_ofFn,ofStream,reindex,Function.comp_def,Prod.mk.injEq]
  refine ⟨congrArg List.ofFn (funext fun i => ?_),congrArg List.ofFn (funext fun i => ?_),trivial⟩
  · exact (hr _).symm
  exact (hc _).symm

end MatrixAlgorithms.COO

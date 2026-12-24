import Applications.SDP.Binary.Moments.Compile
import Applications.SDP.Binary.Moments.Level
import Algorithms.Solvers.SDP.Binary.Maximize

/-! Arbitrary support lists are explicit binary data. In the full hierarchy
the level k is fixed, while n, the rational tolerance and every objective
coefficient are inputs. Costs include generation of masks, products,
coefficient matrices, search budget and all solution coordinates. -/
namespace MatrixAlgorithms.SDP.Moments.Binary
open Turing.MultiTapeTM

section Composition
variable {α : Type} {e : α ↪ List Bool} {n : α → ℕ}
  {s : ∀ a, Supports (n a)} {ε : α → ℚ}

theorem dimensions_polyTime (hs : ComputableInPolyTime (fun a => masks (s a)) e encMasks) :
    ComputableInPolyTime (fun a => (products (s a)).length) e encUnary := by
  have h := pairs_polyTime hs
  have hc : ComputableInPolyTime (fun a => (pairs (masks (s a))).length) e encUnary := by
    unfold encMasks at h
    polytime
  exact hc.of_enc_eq fun _ => by simp

theorem solve_oracle_polyTime (hs : ComputableInPolyTime (fun a => masks (s a)) e encMasks)
    (he : ComputableInPolyTime ε e encRat) :
    Ellipsoid.Binary.OraclePolyTime (d := fun a => (products (s a)).length)
      (fun a c => solve (s a) c (ε a)) e := by
  have hd := dimensions_polyTime hs
  have hL : ComputableInPolyTime (fun a => SDP.Binary.blocks (system (s a))) e
      (encList SDP.Binary.encData) :=
    (compile_polyTime.comp hs).of_enc_eq fun a => congrArg _ (compile_eq (s a)).symm
  have hR : ComputableInPolyTime (fun a => radius (s a)) e encRat := by
    polytime [radius]
  exact SDP.Binary.maximize_oracle_polyTime hd hL hR
    (ComputableInPolyTime.rat_div' (.const 1) (SDP.Binary.weight_polyTime hL)) he

theorem solve_polyTime {c : ∀ a, Values (s a) ℚ}
    (hs : ComputableInPolyTime (fun a => masks (s a)) e encMasks)
    (hc : ComputableInPolyTime (fun a => List.ofFn (c a)) e (encList encRat))
    (he : ComputableInPolyTime ε e encRat) :
    ComputableInPolyTime (fun a => (solve (s a) (c a) (ε a)).map List.ofFn)
      e (encSilentOption (encList encRat)) :=
  (solve_oracle_polyTime hs he).apply hc

end Composition

abbrev Input := Σ n, Supports n

def raw : Input ↪ ℕ × Masks where
  toFun a := (a.1, masks a.2)
  inj' := by
    rintro ⟨n,s⟩ ⟨m,t⟩ h
    obtain ⟨e,f⟩ := Prod.mk.inj h
    dsimp only at e
    subst m
    have eq : s = t := List.map_injective_iff.mpr mask_injective f
    subst t
    rfl

def enc := raw.trans (encProd encUnary encMasks)

theorem access : ComputableInPolyTime (fun a : Input => masks a.2) enc encMasks := by
  have h : ComputableInPolyTime (fun a : Input => (a.1,masks a.2)) enc (encProd encUnary encMasks) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  exact (ComputableInPolyTime.snd _ _).comp h

theorem encoded_solve_polyTime :
    Ellipsoid.Binary.OraclePolyTime (d := fun a : Input × ℚ => (products a.1.2).length)
      (fun a c => solve a.1.2 c a.2) (encProd enc encRat) :=
  solve_oracle_polyTime (n := fun a : Input × ℚ => a.1.1) (s := fun a => a.1.2)
    (access.comp (ComputableInPolyTime.fst enc encRat)) (ComputableInPolyTime.snd _ _)

/-- Each fixed k gives one machine across all dimensions and objectives. -/
theorem level_solve_polyTime (k : ℕ) :
    Ellipsoid.Binary.OraclePolyTime
      (d := fun a : ℕ × ℚ => (products (level a.1 k)).length)
      (fun a c => solve (level a.1 k) c a.2) (encProd encUnary encRat) :=
  solve_oracle_polyTime (n := fun a : ℕ × ℚ => a.1) (s := fun a => level a.1 k)
    ((level_polyTime k).comp (ComputableInPolyTime.fst encUnary encRat))
    (ComputableInPolyTime.snd _ _)

end MatrixAlgorithms.SDP.Moments.Binary

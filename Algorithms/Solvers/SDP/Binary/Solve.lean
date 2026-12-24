import Algorithms.Solvers.SDP.Binary.Output

/-! End-to-end polynomial binary time and space. Parameters can be
computed from any input. The standalone encoding below supplies them
directly as finite lists of tables and reduced binary rationals. -/
namespace MatrixAlgorithms.SDP.Binary
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped RatTable
attribute [local irreducible] RatTable.enc encRat

section Composition
variable {α : Type} {e : α ↪ List Bool} {d n : α → ℕ}
  {P : ∀ a, Pencil (d a) (n a)} {c z : ∀ a, Fin (d a) → ℚ}
  {R S ε δ : α → ℚ}

theorem solve_polyTime (hp : ComputableInPolyTime (fun a => pack (P a)) e encData)
    (hc : ComputableInPolyTime (fun a => List.ofFn (c a)) e (encList encRat))
    (hr : ComputableInPolyTime R e encRat) (hs : ComputableInPolyTime S e encRat)
    (he : ComputableInPolyTime ε e encRat) :
    ComputableInPolyTime (fun a => report ((P a).solve (c a) (R a) (S a) (ε a))) e encOutput := by
  obtain ⟨hd,hn⟩ := JointData.dims hp
  exact (result_polyTime hd hn (JointData.search_polyTime hp hc hr hs he)).of_enc_eq fun _ =>
    congrArg encOutput (result_eq _).symm

theorem bounded_polyTime (hp : ComputableInPolyTime (fun a => pack (P a)) e encData)
    (hc : ComputableInPolyTime (fun a => List.ofFn (c a)) e (encList encRat))
    (hr : ComputableInPolyTime R e encRat) (he : ComputableInPolyTime ε e encRat)
    (hδ : ComputableInPolyTime δ e encRat) :
    ComputableInPolyTime (fun a => report ((P a).bounded (c a) (R a) (ε a) (δ a))) e encOutput := by
  exact solve_polyTime hp hc hr ((cost_polyTime hc hr he hδ).of_enc_eq fun _ =>
    congrArg encRat (cost_eq ..).symm) he

theorem exactPoint_polyTime (hp : ComputableInPolyTime (fun a => pack (P a)) e encData)
    (hc : ComputableInPolyTime (fun a => List.ofFn (c a)) e (encList encRat))
    (hr : ComputableInPolyTime R e encRat) (he : ComputableInPolyTime ε e encRat)
    (hz : ComputableInPolyTime (fun a => List.ofFn (z a)) e (encList encRat))
    (hs : ComputableInPolyTime S e encRat) :
    ComputableInPolyTime (fun a => List.ofFn ((P a).exactPoint (c a) (R a) (ε a) (z a) (S a)))
      e (encList encRat) := by
  exact (recover_polyTime (bounded_polyTime hp hc hr he hs) hz hs).of_enc_eq fun _ =>
    congrArg (encList encRat) (recover_eq ..).symm

end Composition

structure Instance where
  d : ℕ
  n : ℕ
  P : Pencil d n
  c : Fin d → ℚ

def Instance.data : Instance ↪ Data × List ℚ where
  toFun a := (pack a.P, List.ofFn a.c)
  inj' := by
    rintro ⟨d,n,P,c⟩ ⟨u,m,Q,v⟩ eq
    obtain ⟨h,g⟩ := Prod.mk.inj eq
    have hd : d = u := by simpa using congrArg List.length g
    have hn : n = m := congrArg (fun t : Data => t.1.numRows) h
    subst u m
    cases pack_injective h
    cases List.ofFn_injective g
    rfl

def Instance.enc := Instance.data.trans (encProd encData (encList encRat))

theorem Instance.access :
    ComputableInPolyTime (fun a : Instance => (pack a.P,List.ofFn a.c)) Instance.enc
      (encProd encData (encList encRat)) :=
  ComputableInPolyTime.of_eq fun _ => rfl

abbrev Request := Instance × ℚ × ℚ × ℚ
abbrev encRequest := encProd Instance.enc (encProd encRat (encProd encRat encRat))

def minimize (p : Request) := report (p.1.P.bounded p.1.c p.2.1 p.2.2.1 p.2.2.2)

theorem minimize_polyTime : ComputableInPolyTime minimize encRequest encOutput := by
  have h := Instance.access.comp (ComputableInPolyTime.fst Instance.enc
    (encProd encRat (encProd encRat encRat)))
  exact bounded_polyTime (P := fun x : Request => x.1.P) (c := fun x => x.1.c)
    (R := fun x => x.2.1) (ε := fun x => x.2.2.1) (δ := fun x => x.2.2.2)
    ((ComputableInPolyTime.fst _ _).comp h) ((ComputableInPolyTime.snd _ _).comp h)
    (by polytime) (by polytime) (by polytime)

end MatrixAlgorithms.SDP.Binary

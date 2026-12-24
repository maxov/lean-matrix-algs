import Applications.Cut.Nonuniform.Solver.Binary.Accuracy
import Applications.Cut.Nonuniform.Solver.Binary.Free
import Applications.Cut.Nonuniform.Solver.Binary.Round.Work

/-! A single input encoding for nonuniform sparsest cut. Only the two
square rational tables and a unary confidence parameter are supplied. -/
namespace SC.Solver
open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM
open scoped RatTable

structure Request where
  n : ℕ
  C : Fin n → Fin n → ℚ
  D : Fin n → Fin n → ℚ
  t : ℕ

namespace Request

def raw : Request ↪ RatTable × RatTable × ℕ where
  toFun a := (Table.table a.C, Table.table a.D, a.t)
  inj' := by
    rintro ⟨m,C,D,t⟩ ⟨n,X,Y,u⟩ h
    have eq : m = n := congrArg (fun p => p.1.numRows) h
    subst n
    change (Table.table C,Table.table D,t) = (Table.table X,Table.table Y,u) at h
    obtain ⟨a,b,rfl⟩ := Prod.mk.inj h |>.imp_right Prod.mk.inj
    have cx : C = X := by
      funext i j
      simpa [Table.table] using congrArg (fun T : RatTable => T.entry i.val j.val) a
    have dy : D = Y := by
      funext i j
      simpa [Table.table] using congrArg (fun T : RatTable => T.entry i.val j.val) b
    rw [cx,dy]

def input := raw.trans (encProd RatTable.enc (encProd RatTable.enc encUnary))
def output := encList encRat

theorem access :
    ComputableInPolyTime (fun a => Table.table a.C) input RatTable.enc ∧
    ComputableInPolyTime (fun a => Table.table a.D) input RatTable.enc ∧
    ComputableInPolyTime t input encUnary := by
  have h : ComputableInPolyTime raw input (encProd RatTable.enc (encProd RatTable.enc encUnary)) :=
    .of_eq fun _ => rfl
  have g := (ComputableInPolyTime.snd _ _).comp h
  exact ⟨(ComputableInPolyTime.fst _ _).comp h,(ComputableInPolyTime.fst _ _).comp g,
    (ComputableInPolyTime.snd _ _).comp g⟩

def budget (a : Request) := (67108864*a.t)*tapeLength (point a.C a.D)

def cut (a : Request) (l : List Bool) : Finset (Fin a.n) :=
  run a.C a.D (point a.C a.D) (Tapes.rows (67108864*a.t) (tapeLength (point a.C a.D)) l)

def bits {n : ℕ} (S : Finset (Fin n)) := List.ofFn fun i => if i ∈ S then (1:ℚ) else 0

def report (p : Request × List Bool) := bits (p.1.cut p.2)

theorem budget_le (a : Request) (hc : ∀ i j, 0 ≤ a.C i j) (hd : ∀ i j, 0 ≤ a.D i j)
    (hD : ∃ i j, i ≠ j ∧ 0 < a.D i j) :
    a.budget ≤ coinCount a.C a.D a.t := coinCount_leaves_room hc hd hD _

theorem compute :
    ComputableInPolyTime budget input encUnary ∧
    ComputableInPolyTime report (encProd input encBits) output := by
  obtain ⟨hc,hd,ht⟩ := access
  obtain ⟨hb,hr⟩ := fromGram_polyTime (n := n) (C := C) (D := D)
    (G := fun a => point a.C a.D) (point_polyTime hc hd)
    (fun _ => point_symmetric _ _) hc hd ht
  have hp := (freeCut_polyTime (n := n) (C := C) (D := D) hc hd).comp
    (ComputableInPolyTime.fst input encBits)
  refine ⟨hb,?_⟩
  have opt : ComputableInPolyTime
      (fun p : Option (List ℚ) × List ℚ => p.1.elim p.2 id)
      (encProd (encSilentOption (encList encRat)) (encList encRat)) (encList encRat) := by
    polytime
  refine (opt.comp (hp.prod hr)).of_enc_eq fun p => ?_
  cases h : freeCut p.1.C p.1.D <;>
    simp only [report,bits,cut,run,Function.comp_apply,h] <;> rfl

end Request
end SC.Solver

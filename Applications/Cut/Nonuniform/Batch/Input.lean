import Applications.Cut.Nonuniform.Trial.Row
import Applications.Cut.Nonuniform.Projection.Work
import Applications.Cut.Nonuniform.Gram.Work
import Applications.Cut.Nonuniform.Radius.Work

/-! Raw inputs to independent trials and the final cut selection.
All lengths below describe stored input cells. The tape can include an
unused suffix. No factor, distances, scales, or trial scores are encoded. -/
namespace SC.BatchRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.TrialRAM (X Prog bank view lift high low)
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat flat_apply)


structure Input extends GramRAM.Input where
  m : ℕ
  C : Fin n → Fin n → ℚ
  D : Fin n → Fin n → ℚ
  tape : List Bool
  enough : m*tapeLength A ≤ tape.length

abbrev payloadEnc : ValueEncoding Q (ℕ × List ℚ × List ℚ × List Bool) :=
  encProd encWord (encProd Rational.vector (encProd Rational.vector Project.bits))

def payload (a : Input) := (a.m,Scores.entries (Matrix.of a.C),Scores.entries (Matrix.of a.D),a.tape)
def cells (a : Input) := payloadEnc.encode (payload a)
def count (a : Input) := (cells a).length

def encoding : ValueEncoding Q Input :=
  (encProd GramRAM.encoding (encProd encWord payloadEnc)).comap
    (fun a => (a.toInput,count a,payload a)) (by
      rintro ⟨g,m,C,D,u,h⟩ ⟨b,j,A,B,v,f⟩ eq
      simp only [Prod.mk.injEq,payload] at eq
      obtain ⟨rfl,_,rfl,c,d,rfl⟩ := eq
      cases Matrix.of.injective (Scores.entries_injective c)
      cases Matrix.of.injective (Scores.entries_injective d)
      rfl)

theorem encode (a : Input) : encoding.encode a =
    GramRAM.encoding.encode a.toInput ++ .inl (count a) :: cells a := rfl

theorem head_length (a : Input) :
    (GramRAM.encoding.encode a.toInput).length = GramRAM.column a.n := by
  change (Sum.inl a.n :: Sum.inl a.bits ::
    Rational.vector.encode (List.ofFn (flat (Matrix.of a.A)))).length = _
  rw [vectorCells,List.length_cons,List.length_cons,List.length_cons,List.length_ofFn]
  unfold GramRAM.column
  omega

theorem payload_cells (a : Input) : cells a = .inl a.m ::
    (Rational.vector.encode (Scores.entries (Matrix.of a.C)) ++
      (Rational.vector.encode (Scores.entries (Matrix.of a.D)) ++ Project.bits.encode a.tape)) := rfl

theorem tape_cells (l : List Bool) : Project.bits.encode l =
    .inl l.length :: l.map (fun b => Sum.inl (β := ℚ) b.toNat) := by
  have h : (encBool (K := ℚ) (less := fun x y => some (decide (x < y)))).encode =
      (fun x => [Sum.inl (β := ℚ) x.toNat]) := funext fun x => encBool_encode x
  simp only [Project.bits,encList_encode,h,← List.map_eq_flatMap]

theorem count_eq (a : Input) : count a = 4+2*(a.n*a.n)+a.tape.length := by
  rw [count,payload_cells,tape_cells]
  simp only [Scores.entries,vectorCells,List.length_cons,List.length_append,List.length_map,
    List.length_ofFn]
  omega

end SC.BatchRAM

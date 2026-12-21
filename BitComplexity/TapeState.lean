import BitComplexity.Controller

/-! Interpret the arithmetic invariant on physical tapes. Record the
unread suffix separately to use the native read-only input head. -/
namespace BitComplexity.Bit
open Turing Stack
noncomputable section

structure Snapshot where
  state : Option Stage
  rest : Stream
  work : Fin 6 → Stream

def pack (s : Stream) (q : Option Stage) (f : Bool) (x y a z u v : Bits) : Snapshot :=
  ⟨q,s,fun i => (![x,y,if f then z else a,if f then a else z,u,v] i).map Symbol.digit⟩

def snap : Config → Snapshot
  | .ready s p q => pack s (some .ready) false [] [] p q [] []
  | .readX s f x a z => pack s (some (.readX f)) f x [] a z [] []
  | .readY s f x y a z => pack s (some (.readY f)) f x y a z [] []
  | .multiply s f x y a z => pack s (some (.multiply f)) f x y a z [] []
  | .adding s f x y a z u v c => pack s (some (.adding f c)) f x y a z u v
  | .restoreY s f x y z u v => pack s (some (.restoreY f)) f x y [] z u v
  | .restoreA s f x y a z v => pack s (some (.restoreA f)) f x y a z [] v
  | .halt p q => pack [] none false [] [] p q [] []
  | .fault => pack [] none false [] [] [] [] [] []

inductive Consumes : SignType → Stream → Stream → Prop
  | stay (s) : Consumes 0 s s
  | read (b s) : Consumes 1 (b::s) s

def cursor (l s : Stream) : Fin (l.length+2) := ⟨l.length - s.length + 1, by omega⟩

def Snapshot.place (x : Snapshot) (l : Stream) :=
  cfg x.state (cursor l x.rest) x.work

variable {s l t : Stream} {d : SignType}

theorem Consumes.next (h : Consumes d s t) (u : s <:+ l) :
    t <:+ l ∧ moveInputPos (cursor l s) d = cursor l t := by
  cases h with
  | stay => exact ⟨u,moveInputPos_zero _⟩
  | read b s =>
    have len := u.length_le
    refine ⟨(List.suffix_cons _ _).trans u,Fin.ext ?_⟩
    have eq := val_moveInputPos_eq (cursor l (b::t)) 1
    simp only [cursor,List.length_cons,SignType.cast] at eq len ⊢
    omega

theorem symbol (q : Option Stage) (x : Fin 6 → Stream) (u : s <:+ l) :
    (cfg q (cursor l s) x).inputSymbol = s.head? := by
  obtain ⟨p,rfl⟩ := u
  cases s with
  | nil => exact inputSymbol_eq_none_of_boundary (.inr (by simp [cfg,cursor]))
  | cons b s =>
    rw [inputSymbolInner p.length (by simp [cfg,cursor]; omega) (by simp)]
    simp

end
end BitComplexity.Bit

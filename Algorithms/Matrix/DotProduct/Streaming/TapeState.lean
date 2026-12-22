import Algorithms.Matrix.DotProduct.Streaming.Controller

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

def Snapshot.place (x : Snapshot) (l : Stream) :=
  cfg x.state (cursor l x.rest) x.work

end
end BitComplexity.Bit

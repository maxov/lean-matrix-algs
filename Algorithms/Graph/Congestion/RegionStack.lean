import Algorithms.Graph.Congestion.RepackRegion
import Algorithms.Graph.Congestion.Theory.Walk
import Algorithms.Structures.Traversal.Worklist

/-! Two words describe each pending region. Vertices live separately,
in the order in which the regions will be processed. Draws and vertex
sets are proof data and are never stored in a stack record. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Traversal
open MatrixAlgorithms MatrixAlgorithms.Indexed RAMLib RAMLib.Algebraic Finset
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {V : Type} {b k n w : ℕ} {s t : D}

structure Layout (n : ℕ) where
  base : ℕ
  depth : ℕ

namespace Layout
variable (l : Layout n)
def out := l.base + (l.depth+1)*2
def pending := l.out + n*2
def mask := l.pending + n
def tmp := l.mask + n
def limit := l.tmp + n

theorem space : l.limit = l.base + (l.depth+1)*2 + n*5 := by
  unfold limit tmp mask pending out
  omega

def Fits (w : ℕ) := l.limit < 2^w

theorem Fits.bounds {l : Layout n} (h : l.Fits w) :
    l.base ≤ l.out ∧ l.out ≤ l.pending ∧ l.pending ≤ l.mask ∧ l.mask ≤ l.tmp ∧
    l.tmp ≤ l.limit ∧ n < 2^w ∧ l.depth < 2^w := by
  unfold Fits limit tmp mask pending out at *
  omega

end Layout

def descriptor (x : Region V b k) : MatrixAlgorithms.Cells :=
  [.inl x.remaining,.inl x.vertices.card]

variable {l : Layout n} {x y : Region V b k} {xs : List (Region V b k)}

theorem extent (xs : List (Region V b k)) :
    (Stack.imageOf descriptor xs).length = xs.length*2 := by
  rw [Stack.imageOf,Algebraic.Record.cells_length (n := 2) _ (fun _ => rfl),List.length_reverse]

def Pending (l : Layout n) (xs : List (Region V b k)) (s : D) :=
  Stack.Records descriptor s 17 l.base xs

theorem stack_end (h : Worklist.Fits Region.remaining l.depth xs) :
    l.base+(Stack.imageOf descriptor xs).length ≤ l.out := by
  rw [extent,Layout.out]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h.length) _

theorem stack_room (room : l.Fits w) (h : Worklist.Fits Region.remaining l.depth xs) :
    l.base+(Stack.imageOf descriptor xs).length < 2^w := by
  have := room.bounds
  have := stack_end h
  unfold Layout.Fits at room
  omega

theorem descriptor_valid [Fintype V] (e : V ≃ Fin n) (room : l.Fits w)
    (ok : Worklist.Fits Region.remaining l.depth (x::xs)) :
    Algebraic.Record.Valid w (descriptor x) := by
  have card := card_le_univ x.vertices
  rw [Fintype.card_congr e,Fintype.card_fin] at card
  have := room.bounds
  rw [Worklist.Fits] at ok
  simp [Algebraic.Record.Valid,descriptor,admissible]
  omega

theorem Pending.put [Fintype V] (e : V ≃ Fin n) (room : l.Fits w)
    (h : Pending l xs s) (ok : Worklist.Fits Region.remaining l.depth (x::xs))
    (one : s.regs 1 = .inl 1) {i j : Reg} (fi : i ≠ 17) (fj : j ≠ 17)
    (depth : s.regs i = .inl x.remaining) (size : s.regs j = .inl x.vertices.card) :
    ∃ t, Exec w (Algebraic.Record.emit 17 1 [i,j]) s t 4 ∧ Pending l (x::xs) t ∧
      Frame (M := real) {17} (Set.Ico l.base l.out) s t := by
  obtain ⟨t,go,next,fr⟩ := Stack.Records.push (is := [i,j]) h one (by decide)
    (by simp [Ne.symm fi,Ne.symm fj]) (by simp [descriptor,depth,size])
    (stack_room room ok) (descriptor_valid e room ok)
  exact ⟨t,go,next,fr.mono (by rfl) (Set.Ico_subset_Ico (Nat.le_add_right ..) (stack_end ok))⟩

def pushBoth : Block :=
  .seq (Algebraic.Record.emit 17 1 [20,21]) (Algebraic.Record.emit 17 1 [15,22])

theorem Pending.pair [Fintype V] (e : V ≃ Fin n) (room : l.Fits w)
    (h : Pending l xs s) (ok : Worklist.Fits Region.remaining l.depth (x::y::xs))
    (one : s.regs 1 = .inl 1) (dl : s.regs 15 = .inl x.remaining) (dr : s.regs 20 = .inl y.remaining)
    (cl : s.regs 22 = .inl x.vertices.card) (cr : s.regs 21 = .inl y.vertices.card) :
    ∃ t, Exec w pushBoth s t 8 ∧ Pending l (x::y::xs) t ∧
      Frame (M := real) {17} (Set.Ico l.base l.out) s t := by
  obtain ⟨u,right,mid,fr⟩ := h.put e room ok.2 one (i := 20) (j := 21)
    (by decide) (by decide) dr cr
  obtain ⟨t,left,out,last⟩ := mid.put e room ok ((fr.reg 1 (by decide)).trans one)
    (i := 15) (j := 22) (by decide) (by decide) ((fr.reg 15 (by decide)).trans dl)
    ((fr.reg 22 (by decide)).trans cl)
  exact ⟨t,right.seq left,out,fr.trans last⟩

end GraphAlgorithms.Congestion.Network.Traversal

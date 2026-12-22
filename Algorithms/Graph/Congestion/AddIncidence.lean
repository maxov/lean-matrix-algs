import Algorithms.Graph.Congestion.AdjacencyLayout
import Algorithms.Graph.Congestion.Theory.Indexed
import Algorithms.Graph.Incidence.Layout
import Algorithms.Matrix.Sparse.ReadEntry

/-! Read each edge once. Inserting the second incidence uses the
updated directory, so self-loops contribute both records. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Incidences
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Sequence MatrixAlgorithms
variable {V E : Type} [DecidableEq V] [Fintype V] {G : Network V E}
    {a m w p : ℕ} {order : Fin m ≃ E} {s t : D}
local notation "N" => Fintype.card V
local notation "enumV" => Fintype.equivFin V

open scoped Classical

abbrev Partial (G : Network V E) (order : Fin m ≃ E) (a : ℕ) (xs : List (E ⊕ E)) (s : D) :=
  BucketTable.Building s (row enumV a) (slot order a N)
    (fun i => (enumV (G.neighbor i)).val) G.capacityAt G.endpoint xs

def push (src dst : Reg) : Block :=
  .seq (.op (.alu .wordAdd 4 ![12,src])) (BucketTable.insert 4 1 13 14 dst 10)

theorem push_spec {xs : List (E ⊕ E)} {src dst : Reg} {i : E ⊕ E}
    (h : Partial G order a xs s) (fit : limit a N m < 2^w) (new : i ∉ xs)
    (one : s.regs 1 = .inl 1) (dir : s.regs 12 = .inl a)
    (ptr : s.regs 13 = .inl (slot order a N i))
    (x : s.regs src = .inl (enumV (G.endpoint i)).val)
    (y : s.regs dst = .inl (enumV (G.neighbor i)).val)
    (cost : s.regs 10 = .inr (G.capacityAt i)) (tag : dst = 8 ∨ dst = 9) :
    ∃ t, Exec w (push src dst) s t 9 ∧ t.regs 13 = .inl (slot order a N i+3) ∧
      Partial G order a (i::xs) t ∧ Frame (M := real) {4,13,14} (Set.Ico a (limit a N m)) s t := by
  have sp := space enumV order fit
  let u := s.set 4 (.inl (row enumV a (G.endpoint i)))
  have add := exec_wordAdd (dst := 4) dir x ((sp.rows (G.endpoint i)).2.trans fit)
  have hu : Partial G order a xs u := BucketTable.Building.keep h sp (fun _ _ _ => rfl)
  obtain ⟨t,run,ptr',h',fr⟩ := BucketTable.Building.insert (s := u) (ptr := 4)
    (one := 1) (value := 13) (link := 14) (tag := dst) (cost := 10) hu sp new rfl one ptr
    (by rcases tag with rfl|rfl <;> exact y) cost
    (by unfold limit at fit; exact (Fin.isLt (enumV (G.neighbor i))).trans (by omega))
    (by rcases tag with rfl|rfl <;> decide)
  refine ⟨t,add.seq run,ptr',h',?_,fr.mem⟩
  intro j hj
  simp at hj
  exact (fr.reg _ (by simp [hj])).trans (Function.update_of_ne hj.1 _ _)

def addEdge : Block := .seq COO.readEntry (.seq (push 8 9) (push 9 8))

def scratch : Set Reg := {3,4,8,9,10,11,13,14}

structure Header (s : D) (m a p : ℕ) : Prop where
  one : s.regs 1 = .inl 1
  len : s.regs 2 = .inl m
  rows : s.regs 7 = .inl (p+1)
  cols : s.regs 5 = .inl (p+COO.columns m)
  weights : s.regs 6 = .inl (p+COO.weights m)
  dir : s.regs 12 = .inl a

theorem addEdge_spec (i : Fin m) (h : Partial G order a (history order i.val) s)
    (fit : limit a N m < 2^w) (sep : p+3*m+3 ≤ a) (head : Header s m a p)
    (data : OutputsSlice s.mem p (G.indexedBy order).cells)
    (idx : s.regs 3 = .inl i.val) (ptr : s.regs 13 = .inl (a+N+6*i.val)) :
    ∃ t, Exec w addEdge s t 25 ∧ t.regs 3 = .inl (i.val+1) ∧
      t.regs 13 = .inl (a+N+6*(i.val+1)) ∧ Partial G order a (history order (i.val+1)) t ∧
      Frame (M := real) scratch (Set.Ico a (limit a N m)) s t := by
  have small : N < 2^w := by unfold limit at fit; omega
  have ar := (COO.unpack_arrays (s := s) (A := (G.indexedBy order).coords) data).2
  obtain ⟨u,read,inc,x,y,c,mem,reg⟩ := ar.read i idx head.one head.rows head.cols head.weights
    small small (by unfold limit at fit; omega) (by unfold COO.columns; unfold limit at fit; omega)
    (by unfold COO.weights COO.columns; unfold limit at fit; omega)
  have hu := BucketTable.Building.keep (t := u) h (space enumV order fit)
    (fun j _ _ => congrFun mem j)
  have one := (reg 1 (by decide)).trans head.one
  have dir := (reg 12 (by decide)).trans head.dir
  obtain ⟨v,left,mid,hv,fr⟩ := push_spec (src := 8) (dst := 9) hu fit (fresh order i).1 one dir
    (by simpa [slot] using (reg 13 (by decide)).trans ptr) x y c (.inr rfl)
  obtain ⟨t,right,last,ht,ft⟩ := push_spec (src := 9) (dst := 8) hv fit (fresh order i).2
    ((fr.reg _ (by decide)).trans one) ((fr.reg _ (by decide)).trans dir)
    mid ((fr.reg _ (by decide)).trans y) ((fr.reg _ (by decide)).trans x)
    ((fr.reg _ (by decide)).trans c) (.inl rfl)
  rw [history_next]
  have both := fr.trans ft
  refine ⟨_,read.seq (left.seq right),(both.reg _ (by decide)).trans inc,?_,ht,?_,?_⟩
  · rw [last]; simp only [slot,Equiv.symm_apply_apply]; congr 1
  · intro j hj
    simp [scratch] at hj
    exact (both.reg j (by simp [hj])).trans (reg j (by simp [hj]))
  exact fun j hj => (both.mem j hj).trans (congrFun mem _)

end GraphAlgorithms.Congestion.Network.Incidences

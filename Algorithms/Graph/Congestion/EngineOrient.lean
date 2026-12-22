import Algorithms.Machine.Traversal.BucketInsert
import Algorithms.Machine.Record.Fold
import Algorithms.Machine.Sequence.Overlay
import Algorithms.Machine.Algebraic.Order
import Algorithms.Graph.Congestion.EngineCost

/-! Build an adjacency table by scattering the signed edge records. The sign selects the row and the vertex payload. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : Full} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]
variable [Fintype E] {bals targets : V → ℝ}
variable {vertices : V ↪ Fin (Fintype.card V)} {edges : E ↪ Fin (Fintype.card E)}
variable [DecidableEq V]

def rawEdge (G : Network V E) (l : LayoutData V E) (f : E → ℝ) (i : E) : List (ℕ ⊕ ℝ) :=
  [.inl (l.slot i),.inl (l.id (G.src i)),.inl (l.id (G.dst i)),.inr (f i)]

def addEdge (tail head : Fin 65) : Code real 65 :=
  .seq (.op (.alu .wordAdd 7 ![47,tail])) (BucketTable.insert 7 1 3 8 head 6)

def orient : Code real 65 :=
  .branch (.test .lt ![62,6]) (addEdge 4 5)
    (.seq (.op (.alu .sub 6 ![62,6])) (addEdge 5 4))

def edgeRegs : Set (Fin 65) := {3,4,5,6,7,8}

def Staged (G : Network V E) (l : LayoutData V E) (f : E → ℝ) (es : List E) (s : Full) :=
  BucketTable.Holds s l.row l.slot
    (Column.overlay (tag G l (G.pool 0)) (tag G l (G.pool f)) es)
    (Column.overlay (magnitude (G.pool 0)) (magnitude (G.pool f)) es)
    (Buckets.group (G.tailAt f) es) (Buckets.pointers (G.tailAt f) es)

theorem Staged.add (st : Staged G l f es s) (space : Space w b l)
    (nz : f i ≠ 0) (nd : (i::es).Nodup) (one : s.regs 1 = .inl 1) (dir : s.regs 47 = .inl l.buckets)
    (slot : s.regs 3 = .inl (l.slot i)) (val : s.regs 6 = .inr |f i|)
    (a c : Fin 65) (tail : s.regs a = .inl (l.id (G.tailAt f i)))
    (head : s.regs c = .inl (l.id (G.headAt f i))) (which : c = 4 ∨ c = 5) :
    ∃ t, Exec w (addEdge a c) s t 9 ∧ Staged G l f (i::es) t ∧
      RAMLib.Frame (M := real) edgeRegs (Set.Ico l.buckets l.stack) s t := by
  have bd := (space.pool.rows (G.tailAt f i)).2.trans space.pool.fit
  have plus := exec_wordAdd (dst := 7) dir tail bd
  let m := s.set 7 (.inl (l.row (G.tailAt f i)))
  have mid := BucketTable.Holds.keep st (t := m) space.pool (fun _ _ _ => rfl)
  have payload : m.regs c = .inl (tag G l (G.pool f) i) := by
    rw [show m.regs c = s.regs c by simp [m,Data.set,show c ≠ 7 by omega]]
    rw [tag,ite_eq_right (show (G.pool f).value i ≠ 0 from nz)]
    exact head
  obtain ⟨t,e,new,fr⟩ := mid.insert (ptr := 7) (value := 3) (link := 8) (cost := 6) (one := 1)
    (d := magnitude (G.pool f) i) space.pool nd rfl one slot payload val
    (by rw [tag,ite_eq_right (show (G.pool f).value i ≠ 0 from nz)]; exact space.bound _)
    (by rcases which with rfl|rfl <;> decide)
  refine ⟨t,plus.seq e,new,?_,fr.mem⟩
  intro j hj
  simp [edgeRegs] at hj
  rw [fr.reg j (by simp [hj])]
  simp [m,Data.set,hj]


theorem Staged.orient_run (st : Staged G l f es s) (space : Space w b l)
    (nz : f i ≠ 0) (nd : (i::es).Nodup) (one : s.regs 1 = .inl 1) (dir : s.regs 47 = .inl l.buckets)
    (zero : s.regs 62 = .inr 0) (data : [3,4,5,6].map s.regs = rawEdge G l f i) :
    ∃ t, ExecWithin w orient s t 12 ∧ Staged G l f (i::es) t ∧
      RAMLib.Frame (M := real) edgeRegs (Set.Ico l.buckets l.stack) s t := by
  simp only [rawEdge,List.map_cons,List.map_nil,List.cons.injEq] at data
  obtain ⟨slot,src,dst,val,_⟩ := data
  have test := lt_eval w zero val
  by_cases pos : 0 < f i
  · obtain ⟨t,e,new,fr⟩ := st.add space nz nd one dir slot (by rw [abs_of_pos pos,val])
      4 5 (by simpa only [tailAt,ite_eq_left pos] using src)
      (by simpa only [headAt,ite_eq_left pos] using dst) (.inr rfl)
    exact ⟨t,⟨10,by decide,.branch_pos (test.trans (by simp [pos])) e⟩,new,fr⟩
  have neg := exec_sub (w := w) (dst := 6) zero val
  let m := s.set 6 (.inr (0-f i))
  have mid : Staged G l f es m := BucketTable.Holds.keep st space.pool (fun _ _ _ => rfl)
  obtain ⟨t,e,new,fr⟩ := mid.add space nz nd one dir slot
    (by simp [m,Data.set,abs_of_nonpos (le_of_not_gt pos)])
    5 4 (by rw [tailAt,ite_eq_right pos]; exact dst)
    (by rw [headAt,ite_eq_right pos]; exact src) (.inl rfl)
  refine ⟨t,⟨12,by decide,.branch_neg (test.trans (by simp [pos])) (neg.seq e)⟩,new,?_,fr.mem⟩
  intro j hj
  rw [fr.reg j hj]
  simp [edgeRegs] at hj
  simp [m,Data.set,hj]

end GraphAlgorithms.Congestion.Network.Extractor

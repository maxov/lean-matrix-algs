import Algorithms.Machine.Algebraic.ColumnScatter
import Algorithms.Graph.Congestion.EngineScatter

/-! Load a sparse balance column and collect its keys on the active stack. -/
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

def balanceData (l : LayoutData V E) (d : V → ℝ) :=
  (live d).toList.reverse.flatMap (Column.pair l.id d)

omit [Fintype E] [DecidableEq V] in
theorem balance_length (l : LayoutData V E) (d : V → ℝ) :
    (balanceData l d).length = (live d).card * 2 := by
  rw [balanceData,RAMLib.Algebraic.Record.cells_length (n := 2) _ (fun _ => rfl),
    List.length_reverse,Finset.length_toList]

def scatterBalance (base stop : Fin 65) : Code real 65 :=
  .seq (.op (.copy 49 48)) (Column.scatter 44 1 stop base 3 4 5 49)

def balanceRegs : Set (Fin 65) := {44,3,4,5,49}

def balanceCells (l : LayoutData V E) (a z : ℕ) :=
  Set.Ico a z ∪ Set.Ico l.stack l.scratch

omit [Fintype E] in
theorem scatterBalance_spec (space : Space w b l) (d : V → ℝ) (a z : ℕ) (base stop : Fin 65)
    (which : base = 45 ∧ stop = 10 ∨ base = 46 ∧ stop = 11)
    (col : Column s (fun i => a+l.id i) Sum.inr (fun _ => 0))
    (bound : ∀ i, a+l.id i < z) (high : z ≤ l.stack) (sep : l.scratch ≤ p)
    (one : s.regs 1 = .inl 1) (ba : s.regs base = .inl a) (stack : s.regs 48 = .inl l.stack)
    (ptr : s.regs 44 = .inl p) (endAt : s.regs stop = .inl (p+(balanceData l d).length))
    (room : p+(balanceData l d).length < 2^w) (input : OutputsSlice s.mem p (balanceData l d)) :
    ∃ t, ExecWithin w (scatterBalance base stop) s t ((live d).card*10+3) ∧
      Column t (fun i => a+l.id i) Sum.inr d ∧
      Stack.Holds (Machine.leaf l.tree) t 49 l.stack (live d).toList ∧
      t.regs 44 = .inl (p+(balanceData l d).length) ∧
      RAMLib.Frame (M := real) balanceRegs (balanceCells l a z) s t := by
  have len := Finset.card_le_univ (live d)
  have active := space.active
  have copy := exec_copy (dst := 49) stack (by omega : l.stack < 2^w)
  let m := s.set 49 (.inl l.stack)
  have reg (i : Fin 65) (ne : i ≠ 49) : m.regs i = s.regs i := Function.update_of_ne ne _ _
  have top : m.regs 49 = .inl l.stack := by simp [m,Data.set]
  have size : l.stack+(live d).toList.length ≤ l.scratch := by rw [Finset.length_toList]; omega
  have init : Column m (fun i => a+l.id i) Sum.inr (fun _ => 0) := col
  obtain ⟨t,run,out,keys,last,fr⟩ := Column.scatter_spec (xs := (live d).toList)
    (data := d) (index := 3) (src := 4) (tmp := 5)
    init l.inj (fun i => (bound i).trans_le high) (size.trans sep)
    ((reg base (by omega)).trans ba) top (one := 1) one (ptr := 44) ptr
    ((reg stop (by omega)).trans endAt) room input
    (by rcases which with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide)
  rw [Finset.length_toList] at run
  rw [Column.overlay_eq (by intro i no; simp at no; exact no.symm)] at out
  refine ⟨t,(copy.within.seq run).mono (by omega),out,keys,last,?_,?_⟩
  · intro i hi
    exact (fr.reg i hi).trans (reg i (by simp [balanceRegs] at hi; exact hi.2.2.2.2))
  intro j hj
  apply fr.mem
  rintro (⟨i,rfl⟩|⟨lo,lt⟩)
  · exact hj (.inl ⟨Nat.le_add_right ..,bound i⟩)
  exact hj (.inr ⟨lo,lt.trans_le size⟩)

end GraphAlgorithms.Congestion.Network.Extractor

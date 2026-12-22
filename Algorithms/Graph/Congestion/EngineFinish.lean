import Algorithms.Graph.Congestion.EngineBoot

/-! Prefix the result stream with its length computed from the final write cursor. The empty stream has a one-cell result. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.Extractor
open Classical DynamicForest Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib.Algebraic RAMLib.Sequence RAMLib.Algebraic.PathLookup
variable {V E : Type} {w b p h j : ℕ} {G : Network V E}
    {s t u : State} {a : Layout V} {f : E → ℝ} {F : Finset E} {D : V → V → Prop}
    {v x y : V} {i : E} {xs : List V} {es : List E} {q k : ℝ} {idx : Index V}
variable {l : LayoutData V E} {pool : Pool V E} {eng : Engine V E} {o : ℕ}
variable [Fintype V]
variable [Fintype E] {bals targets : V → ℝ}
variable {vertices : V ↪ Fin (Fintype.card V)} {edges : E ↪ Fin (Fintype.card E)}
variable [DecidableEq V]

def finish : Code real 65 :=
  .seq (.seq (.op (.const 4 (.word 3))) <|
    .seq (.op (.alu .wordSub 3 ![50,64])) (.op (.alu .wordDiv 3 ![3,4]))) (.op (.store 64 3))

def withLoader (loader : Code real 65) : Code real 65 :=
  .seq loader <| .seq (RAMLib.Registers.rename low extract) finish

def program := withLoader loadInput

theorem program_size : program.size = 98904 := by rfl

def result (l : LayoutData V E) (xs : List (Shipment V)) :=
  (.inl xs.length : ℕ ⊕ ℝ) :: shipments l xs

omit [Fintype V] [Fintype E] [DecidableEq V] in
theorem finish_spec {s : Full} {xs : List (Shipment V)}
    (ptr : s.regs 64 = .inl (l.output-1)) (cursor : s.regs 50 = .inl (l.output+3*xs.length))
    (mem : OutputsSlice s.mem l.output (shipments l xs)) (pos : 0 < l.output)
    (fit : l.output+3*xs.length < 2^w) (wide : 3 < 2^w) :
    ∃ t, Exec w finish s t 4 ∧ t.regs 64 = .inl (l.output-1) ∧
      OutputsSlice t.mem (l.output-1) (result l xs) := by
  let d := l.output-1
  let n := l.output+3*xs.length
  let u := ((s.set 4 (.inl 3)).set 3 (.inl (n-d))).set 3 (.inl ((n-d)/3))
  have run : Exec (M := real) w (.seq (.op (.const 4 (.word 3))) <|
      .seq (.op (.alu .wordSub 3 ![50,64])) (.op (.alu .wordDiv 3 ![3,4]))) s u 3 :=
    (exec_word wide).seq ((exec_wordSub (i := n) (j := d) (by exact cursor) (by exact ptr) fit
      (by unfold n d; omega)).seq (exec_wordDiv (i := n-d) (j := 3) rfl rfl
        (by unfold n; omega) wide (by decide)))
  have addr : u.regs 64 = .inl d := ptr
  have size : u.regs 3 = .inl xs.length := by
    change (Sum.inl ((n-d)/3) : ℕ ⊕ ℝ) = _
    congr 1; unfold n d; omega
  have side : d < 2^w := by unfold d; omega
  have write := Exec.store (M := real) (k := w) (x := u) (addr := 64) (src := 3) (a := d)
    (by simp [real,model,address,addr,side])
    (by rw [size]; exact decide_eq_true (by omega : xs.length < 2^w))
  refine ⟨_,run.seq write,addr,?_⟩
  rw [result,outputsSlice_cons]
  constructor
  · simp [Data.write,d,size]
  rw [Nat.sub_add_cancel pos]
  intro i hi
  have ne : l.output+i ≠ d := by unfold d; omega
  exact (Function.update_of_ne ne _ _).trans (mem i hi)

end GraphAlgorithms.Congestion.Network.Extractor

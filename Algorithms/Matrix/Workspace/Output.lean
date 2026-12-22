import Algorithms.Matrix.Workspace.Load

/-! Lift an arbitrary memory postcondition through a call that changes one contiguous region. Cells outside the output payload on that page may be used as scratch. -/
namespace MatrixAlgorithms.Workspace
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Registers
noncomputable section
variable {a m n z w b : ℕ} {s t u : Machine} {i j k : Page} {p q r : Slot}
  {x y : Vec n} {l : Cells}

theorem block_spec {len : ℕ} {args : List (Reg × Slot)} {body : Block} {cost : ℕ}
    (P : (ℕ → Cell) → Prop)
    (h : Ready w a s) (nd : (args.map Prod.fst).Nodup)
    (call : ∀ d : D, d.mem = s.mem →
      args.map (fun z => d.regs z.1) = args.map (fun z => get s z.2) →
      ∃ e, ExecWithin w body d e cost ∧ P e.mem ∧ UnchangedOutside d e (base a i) len) :
    ∃ t, ExecWithin w (invokeWith args body) s t (args.length+cost) ∧
      P t.mem ∧ get t = get s ∧ UnchangedOutside s t (base a i) len := by
  obtain ⟨t,run,regs,out,rest⟩ := invokeWith_spec (P := fun e =>
    P e.mem ∧ ∀ j, j < base a i ∨ base a i+len ≤ j → e.mem j = s.mem j)
    (body := body) (cost := cost) h.valid nd (by
      intro d mem setup
      obtain ⟨e,run,out,rest⟩ := call d mem setup
      exact ⟨e,run,out,fun j hj => (rest j hj).trans (congrFun mem j)⟩)
  exact ⟨t,run,out,regs,rest⟩

theorem page_spec {args : List (Reg × Slot)} {body : Block} {cost : ℕ}
    (P : (ℕ → Cell) → Prop)
    (h : Ready w a s) (nd : (args.map Prod.fst).Nodup)
    (call : ∀ d : D, d.mem = s.mem →
      args.map (fun z => d.regs z.1) = args.map (fun z => get s z.2) →
      ∃ e, ExecWithin w body d e cost ∧ P e.mem ∧ UnchangedOutside d e (base a i) a) :
    ∃ t, ExecWithin w (invokeWith args body) s t (args.length+cost) ∧
      P t.mem ∧ Changed a s t i := by
  obtain ⟨t,run,out,regs,rest⟩ := block_spec P h nd call
  exact ⟨t,run,out,regs,rest⟩

theorem Stored.fields (h : Stored a s i x) : Packed a s i (Workspace.fields x) := by
  refine ⟨by simpa [Workspace.fields] using h.size,?_⟩
  intro j hj
  simp only [Workspace.fields,List.length_ofFn] at hj
  simpa [Workspace.fields] using h.data ⟨j,hj⟩

end
end MatrixAlgorithms.Workspace

import Algorithms.Machine.Record.Transform
import Algorithms.Matrix.Indexed.OwnerColumn

/-! Emit one of the three sparse columns across all levels. Both
the level cursor and the output cursor advance inside the loop. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Owner
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open Boundary COO.Layered
variable {m n w p q z : ℕ} {s : D} {ls : List (Fin m → Option (Fin n))}

def level (c : Part) : Block :=
  .seq (.op (.const 3 (.word 0))) <| .seq (gather c) <|
    .seq (.op (.alu .wordAdd 6 ![6,2])) (.op (.alu .wordAdd 6 ![6,1]))

def stream (c : Part) : Block := .loop (belowLength 6 7) (level c)

theorem stream_spec (c : Part) (h : Setup m n s) (cur : s.regs 6 = .inl p)
    (stop : s.regs 7 = .inl z) (dest : s.regs 4 = .inl q)
    (fit : z < 2^w) (small : n < 2^w) (room : q+(ls.flatMap coordinates).length < 2^w)
    (endAt : p+(ls.flatMap labels).length = z)
    (sep : z ≤ q ∨ q+(ls.flatMap coordinates).length ≤ p)
    (data : OutputsSlice s.mem p (ls.flatMap labels)) :
    ∃ t, ExecWithin w (stream c) s t (ls.length*(m*10+7)+2) ∧
      t.regs 4 = .inl (q+(ls.flatMap coordinates).length) ∧
      OutputsSlice t.mem q ((ls.flatMap coordinates).map c.entry) ∧
      ∀ j, j < q ∨ q+(ls.flatMap coordinates).length ≤ j → t.mem j = s.mem j := by
  have eq : ls.flatMap (column c) = (ls.flatMap coordinates).map c.entry := by
    rw [List.map_flatMap]
    rfl
  obtain ⟨t,run,_,_,_,out,cells,fr⟩ := Record.transform_spec (body := level c) (b := m*10+5)
    labels (column c) (fun _ => by simp) (Setup m n) (by
      intro o i j d init src last ptr bound size apart row
      rw [labels_length] at bound apart ⊢
      let a := d.set 3 (.inl 0)
      have zero := exec_word (s := d) (dst := 3) (Nat.two_pow_pos w)
      obtain ⟨e,go,ready,base,out,cells,fr⟩ := gather_spec (s := a) c
        ⟨init.one,init.len,init.rows,init.unit⟩ rfl src ptr (keys_of_labels (s := d) row)
        (by omega : i+m < 2^w) small size (by omega)
      have add := exec_wordAdd (dst := 6) base ready.len (by omega : i+m < 2^w)
      let f := e.set 6 (.inl (i+m))
      have inc := exec_wordAdd (x := f) (dst := 6) (a := 6) (b := 1) (u := i+m) (v := 1)
        rfl ready.one (by omega : i+m+1 < 2^w)
      have loop := zero.within.seq (go.seq (add.seq inc).within)
      refine ⟨_,loop.mono (by omega),⟨ready.one,ready.len,ready.rows,ready.unit⟩,
        by rw [← Nat.add_assoc]; rfl,?_,out,cells,fr⟩
      exact (Frame.saved go 7 (by cases c <;> decide)).trans last)
    fit (by rwa [eq,List.length_map]) endAt (by rwa [eq,List.length_map]) h cur stop dest data
  rw [eq,List.length_map] at out fr
  rw [eq] at cells
  exact ⟨t,run,out,cells,fr⟩

end MatrixAlgorithms.Indexed.Owner

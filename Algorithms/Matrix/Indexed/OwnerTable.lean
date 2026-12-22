import Algorithms.Machine.Record.Writer
import Algorithms.Matrix.Indexed.OwnerStream
import Algorithms.Matrix.Workspace.Owners

/-! Materialize the sparse membership matrix without a coordinate
input. Three scans share the original table of owner labels. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Owner
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open Boundary COO.Layered
variable {m n w p q z lo hi : ℕ} {s : D} {ls : List (Fin m → Option (Fin n))}

structure Input (ls : List (Fin m → Option (Fin n))) (p z : ℕ) (s : D) : Prop
    extends Setup m n s where
  first : s.regs 12 = .inl p
  stop : s.regs 7 = .inl z
  count : s.regs 13 = .inl (ls.flatMap coordinates).length
  data : OutputsSlice s.mem p (ls.flatMap labels)

structure Space (ls : List (Fin m → Option (Fin n))) (p z lo hi w : ℕ) : Prop where
  fit : z < 2^w
  small : n < 2^w
  wide : hi < 2^w
  count : (ls.flatMap coordinates).length < 2^w
  endAt : p+(ls.flatMap labels).length = z
  apart : z ≤ lo ∨ hi ≤ p

theorem Input.keep {t : D} (h : Input ls p z s)
    (reg : ∀ j : Reg, j ∈ [1,2,9,11,12,7,13] → t.regs j = s.regs j)
    (mem : ∀ j, p ≤ j → j < p+(ls.flatMap labels).length → t.mem j = s.mem j) :
    Input ls p z t :=
  ⟨⟨(reg 1 (by decide)).trans h.one,(reg 2 (by decide)).trans h.len,
    (reg 9 (by decide)).trans h.rows,(reg 11 (by decide)).trans h.unit⟩,
    (reg 12 (by decide)).trans h.first,(reg 7 (by decide)).trans h.stop,
    (reg 13 (by decide)).trans h.count,Record.keepSlice h.data mem⟩

def values (c : Part) : Block := .seq (.op (.copy 6 12)) (stream c)

def part (c : Part) : Block := .seq (Record.emit 4 1 [13]) (values c)

def payload (c : Part) (ls : List (Fin m → Option (Fin n))) : Cells :=
  .inl (ls.flatMap coordinates).length :: (ls.flatMap coordinates).map c.entry

theorem part_spec (c : Part) (space : Space ls p z lo hi w) :
    Record.Writer w 4 lo hi (Input ls p z) (part c) (payload c ls)
      (2+(1+(ls.length*(m*10+7)+2))) := by
  have last := space.endAt
  have sep := space.apart
  apply Record.Writer.seq (xs := [.inl (ls.flatMap coordinates).length])
    (ys := (ls.flatMap coordinates).map c.entry)
  · apply Record.Writer.emit (one := 1) (ptr := 4) (is := [13]) (I := Input ls p z)
      (xs := [.inl (ls.flatMap coordinates).length]) space.wide (by decide) (by decide)
      (fun s h => ⟨h.one,congrArg List.singleton h.count⟩)
    · intro x hx
      rw [List.mem_singleton.mp hx]
      exact decide_eq_true space.count
    intro s t h reg mem
    refine h.keep (fun j hj => reg j (by rintro rfl; simp at hj)) ?_
    intro j a b
    exact mem j (by omega)
  intro q s a b h dest
  rw [List.length_map] at b ⊢
  have fit := space.fit
  have wide := space.wide
  have copy := exec_copy (dst := 6) h.first (by omega : p < 2^w)
  let d := s.set 6 (.inl p)
  obtain ⟨t,go,cur,out,fr⟩ := stream_spec (s := d) c
    ⟨h.one,h.len,h.rows,h.unit⟩ rfl h.stop dest fit space.small (by omega) last (by omega) h.data
  have run : ExecWithin w (values c) s t (1+(ls.length*(m*10+7)+2)) := copy.within.seq go
  refine ⟨t,run,h.keep ?_ ?_,cur,out,fr⟩
  · intro j hj
    apply Frame.saved run
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases c <;> decide
  intro j low high
  exact fr j (by omega)


def table : Block := .seq (part .row) (.seq (part .col) (part .unit))

def cells (ls : List (Fin m → Option (Fin n))) :=
  Workspace.coordinateCells (ls.flatMap coordinates) (fun _ => 1)

theorem cells_length (ls : List (Fin m → Option (Fin n))) :
    (cells ls).length = 3*((ls.flatMap coordinates).length+1) := by
  simp only [cells,Workspace.coordinateCells,List.length_append,List.length_cons,List.length_map]
  omega

theorem table_spec (h : Input ls p z s) (dest : s.regs 4 = .inl q)
    (fit : z < 2^w) (small : n < 2^w) (room : q+(cells ls).length < 2^w)
    (endAt : p+(ls.flatMap labels).length = z)
    (sep : z ≤ q ∨ q+(cells ls).length ≤ p) :
    ∃ t, ExecWithin w table s t (3*(ls.length*(m*10+7)+5)) ∧
      t.regs 4 = .inl (q+(cells ls).length) ∧ OutputsSlice t.mem q (cells ls) ∧
      ∀ j, j < q ∨ q+(cells ls).length ≤ j → t.mem j = s.mem j := by
  have count := cells_length ls
  have space : Space ls p z q (q+(cells ls).length) w :=
    ⟨fit,small,room,by omega,endAt,sep⟩
  have write := (part_spec .row space).seq ((part_spec .col space).seq (part_spec .unit space))
  have eq : payload .row ls ++ (payload .col ls ++ payload .unit ls) = cells ls := rfl
  rw [eq] at write
  obtain ⟨t,go,_,cur,data,fr⟩ := write q s le_rfl le_rfl h dest
  exact ⟨t,go.mono (by omega),cur,data,fr⟩

end MatrixAlgorithms.Indexed.Owner

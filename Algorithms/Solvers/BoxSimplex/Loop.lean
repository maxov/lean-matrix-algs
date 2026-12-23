import Algorithms.Solvers.BoxSimplex.Init

/-! Run the saddle solver on resident sparse operators. Only the
precision count needs to fit a word. The iteration counter and the
number of iterations are kept in field registers. -/
noncomputable section
namespace RAMLib.BoxSimplex.Pages
open Cslib.GenericRAM MatrixAlgorithms MatrixAlgorithms.Workspace
variable {X Y : Type} [Fintype X] [Fintype Y]
    {A : X → Y → ℝ} {b : Y → ℝ} {c : X → ℝ} {s : Machine}
    {m n z w a i : ℕ}
local notation "R" => Fintype.card X
local notation "C" => Fintype.card Y

private theorem Resident.tick (h : Resident A m n z w a s) (v : ℝ) :
    Resident A m n z w a (put s 63 v) := by
  refine ⟨h.ready.put_field (by decide) _,?_,?_,?_,?_,?_,?_⟩
  · exact (get_other s v (by decide)).trans h.rows
  · exact (get_other s v (by decide)).trans h.cols
  · exact (get_other s v (by decide)).trans h.precision
  · exact (get_other s v (by decide)).trans h.count
  · exact (get_other s v (by decide)).trans h.one
  intro ab
  obtain ⟨M,eq,mat⟩ := h.matrices ab
  exact ⟨M,eq,mat.keep (fun ph => ph.put_field _ _)⟩

private def Active (A : X → Y → ℝ) (b : Y → ℝ) (c : X → ℝ) (m n z w a i : ℕ)
    (s : Machine) :=
  Resident A m n z w a s ∧ ∃ d, DataAt a s d ∧ d.x 0 = c ∧ d.y 0 = b ∧
    run A b c (factor m) i = (d.state,d.atPoint 2)

private theorem Active.tick (h : Active A b c m n z w a i s) (v : ℝ) :
    Active A b c m n z w a i (put s 63 v) := by
  obtain ⟨h,d,st,x,y,e⟩ := h
  exact ⟨h.tick v,d,⟨fun j => (st.x j).put_field _ _,fun j => (st.y j).put_field _ _⟩,x,y,e⟩

def passCost (r c z m : ℕ) := 230*r + 348*c + 240*z + 24*c*m + 776

private theorem Active.advance (h : Active A b c m n z w a i s)
    (idx : get s 63 = .inr i) :
    ∃ t, ExecWithin w (code turn) s t (passCost R C z m) ∧
      Active A b c m n z w a (i+1) t ∧ Before a s t 2 := by
  obtain ⟨h,d,st,x,y,e⟩ := h
  obtain ⟨t,go,out,fr⟩ := code_spec turn h st idx
  rw [turn_cost] at go
  obtain ⟨bx,by',next,avg⟩ := turn_eval A m i d
  refine ⟨t,go,⟨h.keep fr,_,out,bx.trans x,by'.trans y,?_⟩,fr⟩
  rw [run,e,next,avg,x,y]

def program : Workspace.Program := .seq init (counted 37 38 63 (code turn))

def time (r c z m n : ℕ) := initCost r c + (1 + (n * (passCost r c z m + 1 + 2) + 2))

def space (r c z m a : ℕ) :=
  initCost r c + (1 + ((64+32*a) + (passCost r c z m + 1 + 2)))

structure Result (a : ℕ) (t : Machine) (u : Point X Y) : Prop where
  x : Stored a t (xp 2) (COO.flatten u.x)
  y : Stored a t (yp 2) (COO.flatten u.y)

theorem program_spec (h : Input A b c m n z w a s) :
    ∃ t, Clock.Checked w program s t (time R C z m n) (space R C z m a) ∧
      Input A b c m n z w a t ∧ Result a t (solve A b c (factor m) n) ∧
      Reserved a s t 63 2 := by
  obtain ⟨u,beginRun,st,fr⟩ := init_spec h
  have first : Active A b c m n z w a 0 u :=
    ⟨h.toResident.keep fr,_,st,rfl,rfl,rfl⟩
  let I i t := Active A b c m n z w a i t ∧ Reserved a s t 63 2
  obtain ⟨t,go,⟨⟨last,d,data,x,y,e⟩,res⟩⟩ :=
    counted_spec (n := n) (body := code turn) (b := passCost R C z m) (a := a) (j := 2)
      37 38 63 I ⟨first,fr.reserved _⟩ (fun _ _ z => ⟨z.1.1.count,z.1.1.one⟩)
      (fun _ _ z v => ⟨z.1.tick v,z.2.set le_rfl v⟩) (by
        intro i t hi _ idx
        obtain ⟨v,pass,next,keep⟩ := hi.1.advance idx
        exact ⟨v,pass,⟨next,hi.2.trans (keep.reserved _)⟩,keep⟩)
  have b0 := data.y 0
  have c0 := data.x 0
  rw [y] at b0
  rw [x] at c0
  refine ⟨_,go.prepend beginRun,⟨last,(res.regs _ (by decide)).trans h.zero,c0,b0⟩,?_,res⟩
  rw [solve,e]
  exact ⟨data.x 2,data.y 2⟩

theorem accurate [Nonempty Y] {L : ℕ}
    (h : Input A b c (squarings L n) n z w a s) (norm : Columns A) (hn : 0 < n)
    (bound : ∀ j, |b j| ≤ 2^L) :
    let m := squarings L n
    ∃ t u, Clock.Checked w program s t (time R C z m n) (space R C z m a) ∧
      Input A b c m n z w a t ∧ Reserved a s t 63 2 ∧ Result a t u ∧
      Saddle A b c u (225 * (Nat.log2 C+1 : ℝ)/n) := by
  obtain ⟨t,go,input,out,fr⟩ := program_spec h
  exact ⟨t,_,go,input,fr,out,arithmetic_spec c norm hn bound⟩

end RAMLib.BoxSimplex.Pages

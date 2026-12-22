import Algorithms.Matrix.Indexed.Select

/-! Invert stable selection on a field column, filling unselected
positions with zero. Read exactly one compact entry on a nonzero
mask and none on a zero mask. -/
noncomputable section
namespace MatrixAlgorithms.Indexed.Select
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
variable {α : Type} {w p q a : ℕ} {s : D} {xs : List α} {f : α → ℝ} {mask : α → ℝ}

def fields (xs : List α) (f : α → ℝ) : Cells := xs.map (fun v => .inr (f v))

def compact (xs : List α) (mask f : α → ℝ) :=
  fields (xs.filter (fun v => decide (mask v ≠ 0))) f

def padded (mask f : α → ℝ) (v : α) := if mask v = 0 then 0 else f v

def takeValue : Block :=
  .branch (.test .eq ![8,11]) .skip (Record.read 5 1 [8])

def inflateStep : Block :=
  .seq (Record.read 3 1 [8]) (.seq takeValue (Record.emit 4 1 [8]))

def inflate : Block := .loop (belowLength 3 7) inflateStep

theorem takeValue_spec {x : α} (one : s.regs 1 = .inl 1) (zero : s.regs 11 = .inr 0)
    (bit : s.regs 8 = .inr (mask x)) (src : s.regs 5 = .inl a)
    (data : OutputsSlice s.mem a (compact (x::xs) mask f))
    (fit : a+(compact (x::xs) mask f).length < 2^w) :
    ∃ t b, ExecWithin w takeValue s t 4 ∧ t.regs 8 = .inr (padded mask f x) ∧
      t.regs 5 = .inl b ∧ a ≤ b ∧ b+(compact xs mask f).length < 2^w ∧
      OutputsSlice t.mem b (compact xs mask f) ∧ t.mem = s.mem := by
  have test := eq_eval w bit zero
  by_cases h : mask x = 0
  · have skip : compact (x::xs) mask f = compact xs mask f := by simp [compact,h]
    rw [skip] at data fit
    exact ⟨s,a,⟨1,by decide,.branch_pos (test.trans (by simp [h])) .skip⟩,
      by simpa [padded,h] using bit,src,le_rfl,fit,data,rfl⟩
  have cons : compact (x::xs) mask f = .inr (f x)::compact xs mask f := by
    simp [compact,fields,h]
  rw [cons] at data fit
  rw [List.length_cons] at fit
  obtain ⟨first,tail⟩ := outputsSlice_cons.mp data
  obtain ⟨t,go,pos,val,_,mem⟩ := Record.read_spec (w := w) [8] src one
    (by decide) (by decide) (by decide) (by decide) (by simp; omega)
    (vs := [.inr (f x)]) rfl ⟨first,trivial⟩ (by simp [Record.Valid,admissible])
  rw [padded,ite_eq_right h]
  exact ⟨t,a+1,⟨4,le_rfl,.branch_neg (test.trans (by simp [h])) go⟩,
    (List.cons.inj val).1,pos,by omega,by omega,by rw [mem]; exact tail,mem⟩

theorem inflate_spec (one : s.regs 1 = .inl 1) (zero : s.regs 11 = .inr 0)
    (cur : s.regs 3 = .inl q) (stop : s.regs 7 = .inl (q+xs.length))
    (src : s.regs 5 = .inl a) (dst : s.regs 4 = .inl p)
    (bits : OutputsSlice s.mem q (fields xs mask)) (data : OutputsSlice s.mem a (compact xs mask f))
    (lo : q+xs.length ≤ p) (hi : p+xs.length ≤ a) (fit : a+(compact xs mask f).length < 2^w) :
    ∃ t, ExecWithin w inflate s t (xs.length*10+2) ∧
      OutputsSlice t.mem p (fields xs (padded mask f)) ∧ Outside s t p xs.length := by
  induction xs generalizing s p q a with
  | nil =>
    have no := wordLt_eval (by omega : q < 2^w) (by omega : q+([] : List α).length < 2^w) cur stop
    exact ⟨s,⟨2,by simp,.loop_exit (no.trans (by simp))⟩,by simp [fields,OutputsSlice],fun _ _ => rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at stop lo hi ⊢
    obtain ⟨bit,tail⟩ := outputsSlice_cons.mp bits
    obtain ⟨d,read,next,val,_,mem⟩ := Record.read_spec (w := w) [8] cur one
      (by decide) (by decide) (by decide) (by decide) (by simp; omega)
      (vs := [.inr (mask x)]) rfl ⟨bit,trivial⟩ (by simp [Record.Valid,admissible])
    have save := Frame.saved read.within
    obtain ⟨u,b,load,value,ptr,le,room,rest,same⟩ := takeValue_spec (mask := mask) (x := x)
      ((save 1 rfl).trans one) ((save 11 rfl).trans zero) (List.cons.inj val).1
      ((save 5 rfl).trans src) (by rw [mem]; exact data) fit
    have k := Frame.saved (read.within.seq load)
    obtain ⟨e,write,after,out,keep,fr⟩ := Record.emit_spec (w := w) [8]
      ((k 4 rfl).trans dst) ((k 1 rfl).trans one) (by decide) (by decide) (by simp; omega)
      (vs := [.inr (padded mask f x)]) (by simp [value]) (by simp [Record.Valid,admissible])
    have go : ExecWithin w inflateStep s e 8 := read.within.seq (load.seq write.within)
    have outside : Outside s e p 1 :=
      fun j hj => (fr j hj).trans (congrFun (same.trans mem) j)
    have regs := Frame.saved go
    obtain ⟨t,run,cells,safe⟩ := ih ((regs 1 rfl).trans one) ((regs 11 rfl).trans zero)
      ((keep 3 (by decide)).trans ((Frame.saved load 3 rfl).trans next))
      (by rw [regs 7 rfl,stop]; congr 1; simp; omega)
      ((keep 5 (by decide)).trans ptr) after
      (Record.keepSlice tail (by
        intro j _ hj
        change j < q+1+(fields xs mask).length at hj
        simp [fields] at hj
        exact outside j (by omega)))
      (Record.keepSlice rest (fun j hj _ => fr j (by simp; omega)))
      (by simp; omega) (by simp; omega) room
    have yes := wordLt_eval (by omega : q < 2^w) (by omega : q+(xs.length+1) < 2^w) cur stop
    have loop := Cslib.Program.ExecWithin.loop_iter (yes.trans (by simp)) go run
    refine ⟨t,loop.mono (by omega),outputsSlice_cons.mpr ⟨?_,cells⟩,
      fun j hj => (safe j (by simp; omega)).trans (outside j (by omega))⟩
    exact (safe p (.inl (by simp))).trans out.1

end MatrixAlgorithms.Indexed.Select

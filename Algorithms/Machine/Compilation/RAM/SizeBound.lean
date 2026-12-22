import Algorithms.Machine.Compilation.RAM.Transfer

/-! Static wire length from the two table sizes and input heights.
There is no bound on intermediate fraction heights. -/
namespace BitComplexity.Wire.RAM
noncomputable section
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib.Algebraic

open Cell

def Fields (s : Store) (w b : ℕ) : Prop :=
  ∀ a ∈ s.1 ++ s.2, a.1 < 2^w ∧ a.2.2.1 < 2^w ∧
    a.2.2.2.1.1 < 2^b ∧ a.2.2.2.1.2 < 2^b ∧ a.2.2.2.2 < 2^b

def space (entries w b : ℕ) := entries * (2*2^w + 3*2^b + 2) + 2

theorem prod_size {X Y : Type} [Format X] [Format Y] (x : X) (y : Y) :
    (encode (x,y)).length = (encode x).length + (encode y).length :=
  List.length_append

theorem table_size {X : Type} [Format X] (l : List X) (c : ℕ) (h : ∀ a ∈ l, (encode a).length + 1 ≤ c) :
    (encode l).length ≤ l.length * c + 1 := by
  change (series l).length ≤ _
  induction l with
  | nil => simp [series]
  | cons x l ih =>
    have g := h x (by simp)
    have t := ih (fun a e => h a (by simp [e]))
    simp only [series,List.length_cons,List.length_append,Nat.succ_mul]
    omega

theorem size {s : Store} {w b : ℕ} (h : Fields s w b) :
    (encode s).length ≤ space (s.1.length+s.2.length) w b := by
  have cell : ∀ a ∈ s.1 ++ s.2, (encode a).length+1 ≤ 2*2^w + 3*2^b + 2 := by
    rintro ⟨k,tag,j,⟨u,v⟩,d⟩ ha
    have := h _ ha
    have bit : (encode tag).length = 1 := rfl
    simp only [prod_size,unary_size,bit] at *
    omega
  have left := table_size s.1 _ (fun a ha => cell a (List.mem_append_left _ ha))
  have right := table_size s.2 _ (fun a ha => cell a (List.mem_append_right _ ha))
  change (encode (s.1,s.2)).length ≤ _
  rw [prod_size,space,add_mul]
  omega

theorem cursor_size {s : Store} {w b pc : ℕ} (h : Fields s w b) :
    (encode (pc,s)).length ≤ pc+1+space (s.1.length+s.2.length) w b := by
  rw [prod_size,unary_size]
  exact Nat.add_le_add_left (size h) _

def whole {r : ℕ} (p : Program M r) :=
  program p (Proc.self Cursor) (Proc.self Cursor)

def wholeBudget {r : ℕ} (p : Program M r) :=
  budget p (Proc.self Cursor) (Proc.self Cursor)

theorem table_time {r n w b pc T : ℕ} {s : Store} {p : Program M r} {t : State M r} {v}
    (h : Fields s w b) (run : Runs w p (state (pc,s)) t n)
    (halt : step w p t = .halt v) (steps : n+1 ≤ T) :
    let N := pc+1+space (s.1.length+s.2.length) w b
    let time := 2*wholeBudget p T N + 4*N + 4
    ∃ z, decode z.2 = t.data ∧ val (result z) = v ∧
      (compile (whole p)).ComputesInTimeAndSpace (encode (pc,s)) (encode z)
        time (3*(time+1)) := by
  obtain ⟨z,data,out,cost⟩ := priced (Proc.self Cursor) (Proc.self Cursor)
    (pc,s) run halt (cursor_size h) steps
  exact ⟨z,data,out,cost.computes (cursor_size h)⟩

end
end BitComplexity.Wire.RAM

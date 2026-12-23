import Algorithms.Solvers.BoxSimplex.Step

/-! Initialize all scratch pages from arbitrary contents. Fill the simplex
vectors with ones and normalize them, so no field-valued dimension or
initial solution is required. -/
noncomputable section
namespace RAMLib.BoxSimplex.Pages
open Cslib.GenericRAM MatrixAlgorithms MatrixAlgorithms.Workspace

private def pair (i : Idx) : Workspace.Program :=
  .seq (fill 34 39 (xp i)) <| .seq (fill 35 38 (yp i)) (Workspace.normalize 35 (yp i))

private def setup : List Idx → Workspace.Program
  | [] => .skip
  | i::is => .seq (setup is) (pair i)

private def order : List Idx := (List.finRange 14).map Fin.succ

def init := setup order

def initCost (r c : ℕ) := 14*(4*r+18*c+29)

variable {X Y : Type} [Fintype X] [Fintype Y]
    {A : X → Y → ℝ} {a w m n z : ℕ} {s : Machine}
local notation "R" => Fintype.card X
local notation "C" => Fintype.card Y

structure Input (A : X → Y → ℝ) (b : Y → ℝ) (c : X → ℝ) (m n z w a : ℕ)
    (s : Machine) : Prop extends Resident A m n z w a s where
  zero : get s 39 = .inr 0
  x : Stored a s (xp 0) (COO.flatten c)
  y : Stored a s (yp 0) (COO.flatten b)

variable {b : Y → ℝ} {c : X → ℝ}

private def Blank (X Y : Type) [Fintype X] [Fintype Y]
    (a : ℕ) (s : Machine) (i : Idx) :=
  Stored a s (xp i) (COO.flatten (0 : X → ℝ)) ∧
  Stored a s (yp i) (COO.flatten (uniform (Y := Y)))

private theorem setup_spec (h : Input A b c m n z w a s) (is : List Idx)
    (nz : ∀ i ∈ is, i ≠ 0) :
    ∃ t, ExecWithin w (setup is) s t (is.length*(4*R+18*C+29)) ∧
      Before a s t 4 ∧ ∀ i ∈ is, Blank X Y a t i := by
  induction is with
  | nil => exact ⟨s,⟨0,by simp,.skip⟩,⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩,by simp⟩
  | cons i is ih =>
    have pos := nz i (List.mem_cons_self ..)
    have ival : 0 < i.val := Nat.pos_of_ne_zero (fun eq => pos (Fin.ext eq))
    have xi : 4 ≤ xp i := by change 4 ≤ 2+2*i.val; omega
    have yi : 4 ≤ yp i := by change 4 ≤ 3+2*i.val; omega
    obtain ⟨u,run,fr,blanks⟩ := ih (fun j e => nz j (List.mem_cons_of_mem _ e))
    have start := h.toResident.keep (fr.shrink (by decide))
    obtain ⟨v,ex,x,wx⟩ := fill_spec start.ready start.rows ((congrFun fr.regs _).trans h.zero)
      h.x.size (xp i)
    have mid := start.keep (wx.before (xp_lo i))
    obtain ⟨d,ey,y,wy⟩ := fill_spec mid.ready mid.cols mid.one h.y.size (yp i)
    have next := mid.keep (wy.before (yp_lo i))
    obtain ⟨t,en,out,wn⟩ := Workspace.normalize_spec next.ready next.cols y
    have pass := run.seq (ex.seq (ey.seq en))
    have eq : Vector.normalized (fun _ : Fin C => (1:ℝ)) =
        COO.flatten (uniform (Y := Y)) := by
      funext k
      simp [Vector.normalized,COO.flatten,uniform]
    rw [eq] at out
    refine ⟨t,pass.mono (by rw [List.length_cons,Nat.add_mul is.length 1,one_mul]; omega),
      ((fr.thenWrite wx xi).thenWrite wy yi).thenWrite wn yi,?_⟩
    intro j hj
    by_cases same : j = i
    · subst j
      exact ⟨wn.vector (wy.vector x (diff _ _)) (diff _ _),out⟩
    obtain ⟨xj,yj⟩ := blanks j ((List.mem_cons.mp hj).resolve_left same)
    have ne (p q : Idx) (h : p ≠ q) : xp p ≠ xp q ∧ yp p ≠ yp q := by
      constructor <;> intro e <;> apply h <;> apply Fin.ext
      · have : 2+2*p.val = 2+2*q.val := congrArg Fin.val e
        omega
      · have : 3+2*p.val = 3+2*q.val := congrArg Fin.val e
        omega
    exact ⟨wn.vector (wy.vector (wx.vector xj (ne j i same).1) (diff _ _)) (diff _ _),
      wn.vector (wy.vector (wx.vector yj (diff _ _).symm) (ne j i same).2) (ne j i same).2⟩

def start (b : Y → ℝ) (c : X → ℝ) : Buffers X Y :=
  ⟨fun i => if i = 0 then c else 0,fun i => if i = 0 then b else uniform⟩

theorem init_spec (h : Input A b c m n z w a s) :
    ∃ t, ExecWithin w init s t (initCost R C) ∧
      DataAt a t (start b c) ∧ Before a s t 2 := by
  have nz : ∀ i ∈ order, i ≠ 0 := by decide
  have all : ∀ i : Idx, i ≠ 0 → i ∈ order := by decide
  obtain ⟨t,run,fr,blanks⟩ := setup_spec h order nz
  refine ⟨t,run,⟨fun i => ?_,fun i => ?_⟩,fr.shrink (by decide)⟩
  · by_cases eq : i = 0
    · subst i; exact fr.vector h.x (by decide)
    simpa only [start,ite_eq_right eq] using (blanks i (all i eq)).1
  by_cases eq : i = 0
  · subst i; exact fr.vector h.y (by decide)
  simpa only [start,ite_eq_right eq] using (blanks i (all i eq)).2

end RAMLib.BoxSimplex.Pages

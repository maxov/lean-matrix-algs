import Applications.Cut.Nonuniform.Batch.Input

/-! The matrix is disposable. Before factorization, move the other
inputs past both the original input and the maximum factor extent.
The radii and all completed scores occupy disjoint intervals. -/
namespace SC.BatchRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.TrialRAM (X Prog bank view lift high low)
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat flat_apply)

variable {n w p q i j t : ℕ} {s b c : X} {a : Input}

def ceiling (a : Input) := GramRAM.top a.n (GramRAM.width a.toInput)
def destination (a : Input) := ceiling a+a.n*a.n+1+count a
def cap (a : Input) := destination a+2
def dem (a : Input) := cap a+a.n*a.n+1
def signs (a : Input) := dem a+a.n*a.n+1
def rows (a : Input) := destination a+count a
def space (a : Input) := rows a+a.m*a.n+a.m

def startFactor (a : Input) := ceiling a-(factor a.A).1*a.n
abbrev dist (a : Input) := distances (factor a.A).2
abbrev scales (a : Input) := (rationalScales (dist a)).card

theorem rows_eq (a : Input) : rows a = signs a+a.tape.length := by
  unfold rows signs dem cap
  have := count_eq a
  omega

theorem low_le (a : Input) :
    low a.n ≤ GramRAM.floorPtr a.n (GramRAM.width a.toInput) := by
  have := GramRAM.intermediate a.n a.bits
  unfold low MeshRAM.inner MeshRAM.keys MeshRAM.table GramRAM.floorPtr GramRAM.scratch
    GramRAM.column GramRAM.width GramRAM.limit
  omega

theorem column_le (a : Input) : GramRAM.column a.n ≤ ceiling a := by
  unfold ceiling GramRAM.top GramRAM.floorPtr GramRAM.scratch
  omega

theorem above (a : Input) : low a.n ≤ ceiling a := by
  have := low_le a
  unfold ceiling GramRAM.top
  omega

theorem factor_le (a : Input) : (factor a.A).1 ≤ ceiling a := by
  have dim := factor_size a.A
  rw [Fintype.card_fin] at dim
  by_cases e : a.n = 0
  · have h : 3*a.n = 0 := by omega
    rw [h,Nat.zero_mul] at dim
    omega
  · rw [Fin.sort_univ] at dim
    have le := dim.trans (Nat.mul_le_mul_left _ a.bound)
    have t := le.trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero e))
    unfold ceiling GramRAM.top
    exact t.trans (Nat.le_add_left ..)

def Fits (w : ℕ) (a : Input) : Prop := space a < 2^w

theorem Fits.pre (h : Fits w a) : ceiling a+a.n*a.n+1+count a+count a < 2^w :=
  lt_of_le_of_lt (by change rows a ≤ space a; unfold space; omega) h

theorem Fits.top (h : Fits w a) : ceiling a < 2^w := by have := h.pre; omega

theorem Fits.fits (h : Fits w a) : rows a+a.m*a.n < 2^w :=
  (Nat.le_add_right _ a.m).trans_lt h

theorem Fits.dim (h : Fits w a) : a.n < 2^w := by
  have := above a
  have := h.top
  unfold low MeshRAM.inner MeshRAM.keys MeshRAM.table at *
  omega

theorem Fits.small (h : Fits w a) : a.m < 2^w :=
  (Nat.le_add_left a.m (rows a+a.m*a.n)).trans_lt h

theorem Fits.stride (h : Fits w a) : tapeLength a.A < 2^w := by
  have := factor_le a
  have := Radii.card_le (dist a)
  have := h.pre
  change (factor a.A).1+(rationalScales (dist a)).card < 2^w
  omega

end SC.BatchRAM

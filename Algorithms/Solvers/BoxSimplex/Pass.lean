import Algorithms.Solvers.BoxSimplex.Pages

/-! Elementary passes in a saddle iteration. Prove page updates, input
preservation and cost once, then assemble the iteration by composition. -/
noncomputable section
namespace RAMLib.BoxSimplex.Pages
open Cslib.GenericRAM MatrixAlgorithms MatrixAlgorithms.Workspace MatrixAlgorithms.Kernel

structure Action where
  eval : ℕ → ℝ → ℝ → ℝ
  op : Block
  cost : ℕ
  spec : ∀ i : ℕ, PairOp op (.inr i) (.inr 1) (eval i) cost

def Action.of {f : ℝ → ℝ → ℝ} (s : MatrixAlgorithms.Scalar f) : Action :=
  ⟨fun _ => f,s.code,s.cost,fun _ => PairOp.of_binary s.correct _ _⟩

def blend : Action :=
  ⟨fun i x y => (i+1:ℝ)⁻¹ * (i*x+y),Workspace.average,4,fun i => by
    simpa only [div_eq_inv_mul] using average_spec i⟩

inductive Pass
  | x (op : Action) (i j k : Idx)
  | y (op : Action) (i j k : Idx)
  | mul (ab : Bool) (j : Fin 14)
  | adj (ab : Bool) (i : Idx)
  | exponential (i : Idx)
  | normalize (i : Idx)

def product (ab : Bool) (i : Idx) :=
  applyOp 34 35 (page ab) (yp i) (xp 14) Operator.sparse

def adjoint (ab : Bool) (i : Idx) :=
  applyOp 35 34 (page ab) (xp i) (yp 14) Operator.adjointCode

def Pass.code : Pass → Workspace.Program
  | .x op i j k => zip 34 63 38 (xp i) (xp j) (xp k) op.op
  | .y op i j k => zip 35 63 38 (yp i) (yp j) (yp k) op.op
  | .mul ab j => product ab j.castSucc
  | .adj ab i => adjoint ab i
  | .exponential i => Kernels.scale 36 35 (yp i)
  | .normalize i => Workspace.normalize 35 (yp i)

def Pass.cost (r c z m : ℕ) : Pass → ℕ
  | .x op _ _ _ => 10+r*(op.cost+9)
  | .y op _ _ _ => 10+c*(op.cost+9)
  | .mul .. => 7+(4*r+16*z+15)
  | .adj .. => 7+(4*c+16*z+15)
  | .exponential _ => c*(8*m+17)+7
  | .normalize _ => 14*c+15

variable {X Y : Type} [Fintype X] [Fintype Y] (A : X → Y → ℝ)

def Pass.eval (m l : ℕ) (d : Buffers X Y) : Pass → Buffers X Y
  | .x op i j k => d.setX k fun a => op.eval l (d.x i a) (d.x j a)
  | .y op i j k => d.setY k fun a => op.eval l (d.y i a) (d.y j a)
  | .mul ab j => d.setX 14 (forward A ab (d.y j.castSucc))
  | .adj ab i => d.setY 14 (backward A ab (d.x i))
  | .exponential i => d.setY i fun a => factor m (d.y i a)
  | .normalize i => d.setY i fun a => d.y i a / ∑ b, d.y i b

variable {A} {a w m n z l : ℕ} {s : Machine} {d : Buffers X Y}
local notation "R" => Fintype.card X
local notation "C" => Fintype.card Y

theorem Pass.spec (p : Pass) (h : Resident A m n z w a s) (state : DataAt a s d)
    (idx : get s 63 = .inr l) :
    ∃ t, ExecWithin w p.code s t (p.cost R C z m) ∧
      DataAt a t (p.eval A m l d) ∧ Before a s t 2 := by
  cases p with
  | x op i j k =>
    obtain ⟨t,e,out,fr⟩ := zip_spec (k := xp k)
      (v := COO.flatten (fun u => op.eval l (d.x i u) (d.x j u))) (op.spec l)
      h.ready h.rows (state.x i) (state.x j) idx h.one rfl
    exact ⟨_,e,state.setX out fr,fr.before (xp_lo _)⟩
  | y op i j k =>
    obtain ⟨t,e,out,fr⟩ := zip_spec (k := yp k)
      (v := COO.flatten (fun u => op.eval l (d.y i u) (d.y j u))) (op.spec l)
      h.ready h.cols (state.y i) (state.y j) idx h.one rfl
    exact ⟨_,e,state.setY out fr,fr.before (yp_lo _)⟩
  | mul ab j =>
    obtain ⟨M,eq,mat⟩ := h.matrices ab
    have lt : yp j.castSucc < xp 14 := by change 3+2*j.val < 30; omega
    obtain ⟨t,e,out,fr⟩ := mat.forward h.ready h.rows h.cols (state.y j.castSucc)
      (state.x 14).size (by cases ab <;> decide) lt (eq.forward _)
    exact ⟨_,e,state.setX out fr,fr.before (xp_lo _)⟩
  | adj ab i =>
    obtain ⟨M,eq,mat⟩ := h.matrices ab
    have lt : xp i < yp 14 := by change 2+2*i.val < 31; omega
    obtain ⟨t,e,out,fr⟩ := mat.adjoint h.ready h.cols h.rows (state.x i)
      (state.y 14).size (by cases ab <;> decide) lt (eq.backward _)
    exact ⟨_,e,state.setY out fr,fr.before (yp_lo _)⟩
  | exponential i =>
    obtain ⟨t,e,out,fr⟩ := Kernels.scale_spec h.ready h.precision h.cols (state.y i)
    exact ⟨_,e,state.setY (v := fun u => factor m (d.y i u)) out fr,fr.before (yp_lo _)⟩
  | normalize i =>
    obtain ⟨t,e,out,fr⟩ := Workspace.normalize_spec h.ready h.cols (state.y i)
    have eq : Vector.normalized (COO.flatten (d.y i)) =
        COO.flatten (fun u => d.y i u / ∑ b, d.y i b) := by
      unfold Vector.normalized
      rw [COO.sum_flatten]
      rfl
    rw [eq] at out
    exact ⟨_,e,state.setY out fr,fr.before (yp_lo _)⟩

def code : List Pass → Workspace.Program
  | [] => .skip
  | p::ps => .seq p.code (code ps)

def cost (r c z m : ℕ) (ps : List Pass) := (ps.map (Pass.cost r c z m)).sum

def evaluate (A : X → Y → ℝ) (m l : ℕ) (d : Buffers X Y) (ps : List Pass) :=
  ps.foldl (Pass.eval A m l) d

theorem code_spec (ps : List Pass) (h : Resident A m n z w a s) (state : DataAt a s d)
    (idx : get s 63 = .inr l) :
    ∃ t, ExecWithin w (code ps) s t (cost R C z m ps) ∧
      DataAt a t (evaluate A m l d ps) ∧ Before a s t 2 := by
  induction ps generalizing s d with
  | nil => exact ⟨s,⟨0,le_rfl,.skip⟩,state,⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩⟩
  | cons p ps ih =>
    obtain ⟨u,run,x,fr⟩ := p.spec h state idx
    obtain ⟨t,go,y,f⟩ := ih (h.keep fr) x ((congrFun fr.regs _).trans idx)
    exact ⟨_,run.seq go,y,fr.trans f⟩

end RAMLib.BoxSimplex.Pages

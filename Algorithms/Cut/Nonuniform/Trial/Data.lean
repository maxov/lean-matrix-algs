import Algorithms.Cut.Nonuniform.Trial.Theory.Reindex
import Algorithms.Cut.Nonuniform.Mesh.Call
import Algorithms.Cut.Nonuniform.Weight.Work
import Algorithms.Machine.RAM.Registers

/-! Lower registers are shared by the existing rational kernels. The
outer loops use the remaining registers, with the same physical memory. -/
namespace SC.TrialRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat)

abbrev X := Data Q 48
abbrev Prog := Code Q 48

def bank : Fin 28 ↪ Fin 48 :=
  ⟨fun i => ⟨i.val,by omega⟩,fun _ _ h => Fin.ext (congrArg (fun j : Fin 48 => j.val) h)⟩

abbrev view (s : X) := Registers.view bank s
abbrev lift (c : Scores.Block) := Registers.rename bank c
abbrev low (n : ℕ) := MeshRAM.inner n+n

variable {n w p q r i j t : ℕ} {s a b : X} {d : Fin n → Fin n → ℚ}
    {v : Fin n → ℚ} {σ : Index d → Bool} {x : Fin n} {u : Index d} {z : ℚ}

theorem high (s : X) (a : Scores.State) (i : Fin 48) (hi : 28 ≤ i) :
    (Registers.merge bank s a).regs i = s.regs i :=
  Registers.other bank s a i (fun j eq => by have := congrArg Fin.val eq; simp [bank] at this; omega)

def Stable (s a : X) (k : Fin 48) := ∀ j : Fin 48, 28 ≤ j → j < k → a.regs j = s.regs j

theorem Stable.trans {k : Fin 48} (f : Stable s a k) (g : Stable a b k) : Stable s b k :=
  fun j hj le => (g j hj le).trans (f j hj le)

theorem Stable.cut {k l : Fin 48} (f : Stable s a k) (le : l ≤ k) : Stable s a l :=
  fun j hj jl => f j hj (jl.trans_le le)

theorem stable {k : Fin 48} {c : Prog} (run : ExecWithin w c s a t)
    (check : c.ops.all fun o => (Frame.destination o).all fun r => decide (r < 28 ∨ k ≤ r)) :
    Stable s a k := by
  intro j h l
  apply Frame.reg_of_untouched run
  intro o ho eq
  have e := List.all_eq_true.mp check o ho
  rw [eq] at e
  have : j < 28 ∨ k ≤ j := of_decide_eq_true e
  omega

def Away (s a : X) (n : ℕ) := ∀ j, j < MeshRAM.keys n ∨ low n ≤ j → a.mem j = s.mem j

structure Inputs (s : X) (w r q p : ℕ) (d : Fin n → Fin n → ℚ) (v : Fin n → ℚ)
    (σ : Index d → Bool) : Prop where
  zero : s.regs 28 = .inl 0
  one : s.regs 29 = .inl 1
  len : s.regs 30 = .inl n
  count : s.regs 31 = .inl (rationalScales d).card
  radius : s.regs 32 = .inl r
  signs : s.regs 33 = .inl q
  dst : s.regs 34 = .inl p
  vec : ArrayAt (view s) w 3 v
  mat : ArrayAt (view s) w (MeshRAM.table n) (flat (Matrix.of d))
  radii : ArrayAt (view s) w r (Radii.atRank d)
  bits : ∀ u : Index d, s.mem (q+u.val) = .inl (σ u).toNat
  rr : low n ≤ r
  rq : low n ≤ q
  rp : low n ≤ p
  fit : q+(rationalScales d).card < 2^w
  room : p+n < 2^w

theorem Inputs.frame (h : Inputs s w r q p d v σ) (keep : Stable s a 35)
    (mat : ∀ j, j < MeshRAM.keys n → a.mem j = s.mem j)
    (radii : ∀ u : Index d, a.mem (r+u.val) = s.mem (r+u.val))
    (bits : ∀ u : Index d, a.mem (q+u.val) = s.mem (q+u.val)) :
    Inputs a w r q p d v σ := by
  refine ⟨(keep 28 (by decide) (by decide)).trans h.zero,
    (keep 29 (by decide) (by decide)).trans h.one,(keep 30 (by decide) (by decide)).trans h.len,
    (keep 31 (by decide) (by decide)).trans h.count,(keep 32 (by decide) (by decide)).trans h.radius,
    (keep 33 (by decide) (by decide)).trans h.signs,(keep 34 (by decide) (by decide)).trans h.dst,
    ⟨h.vec.fit,?_⟩,⟨h.mat.fit,?_⟩,⟨h.radii.fit,fun u => (radii u).trans (h.radii.cell u)⟩,
    fun u => (bits u).trans (h.bits u),h.rr,h.rq,h.rp,h.fit,h.room⟩
  · exact fun x => (mat _ (by unfold MeshRAM.keys MeshRAM.table; omega)).trans (h.vec.cell x)
  · exact fun u => (mat _ (by unfold MeshRAM.keys; omega)).trans (h.mat.cell u)

theorem Inputs.keep (h : Inputs s w r q p d v σ) (keep : Stable s a 35) (away : Away s a n) :
    Inputs a w r q p d v σ :=
  h.frame keep (fun j hj => away j (Or.inl hj))
    (fun _ => away _ (Or.inr (h.rr.trans (Nat.le_add_right ..))))
    (fun _ => away _ (Or.inr (h.rq.trans (Nat.le_add_right ..))))

end SC.TrialRAM

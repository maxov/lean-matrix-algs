module
public import Algorithms.Foundations.Sequence.Plan

/-! Instrument the boundary descent with a log for each output tree.
In an overflow, each new root gets its own log. A level emits at most
four parent entries, including when a four-way branch splits in two. -/
@[expose] public section
noncomputable section
namespace RAMLib.Sequence
variable {α : Type} {h k : ℕ}

inductive Batch (α : Type) (h : ℕ)
  | one (x : Tree α h) (u : Log α)
  | pair (x y : Tree α h) (u v : Log α)

namespace Batch
open Guide

def erase : Batch α h → Carry α h
  | .one x _ => .one x
  | .pair x y .. => .pair x y

def size : Batch α h → ℕ
  | .one _ u => u.length
  | .pair _ _ u v => u.length+v.length

def Valid [DecidableEq α] (g : Guide α) : Batch α h → Prop
  | .one x u => Builds g x u
  | .pair x y u v => Builds g x u ∧ Builds g y v

def left (b : Tree α h) : Batch α h → Batch α (h+1)
  | .one x u => .one (.two x b) (u ++ Guide.pair x b)
  | .pair x y u v => .one (.three x y b) (u ++ v ++ triple x y b)

def right (a : Tree α h) : Batch α h → Batch α (h+1)
  | .one x u => .one (.two a x) (u ++ Guide.pair a x)
  | .pair x y u v => .one (.three a x y) (u ++ v ++ triple a x y)

def left₂ (b c : Tree α h) : Batch α h → Batch α (h+1)
  | .one x u => .one (.three x b c) (u ++ triple x b c)
  | .pair x y u v => .pair (.two x y) (.two b c) (u ++ v ++ Guide.pair x y) (Guide.pair b c)

def right₂ (a b : Tree α h) : Batch α h → Batch α (h+1)
  | .one x u => .one (.three a b x) (u ++ triple a b x)
  | .pair x y u v => .pair (.two a b) (.two x y) (Guide.pair a b) (u ++ v ++ Guide.pair x y)

def finish : Batch α h → Chunk α × Log α
  | .one x u => (⟨h,x⟩,u)
  | .pair x y u v => (⟨h+1,.two x y⟩,u ++ v ++ Guide.pair x y)

variable (z : Batch α h) (a b : Tree α h)

@[simp] theorem erase_left : (z.left b).erase = z.erase.pushLeft b := by cases z <;> rfl
@[simp] theorem erase_right : (z.right a).erase = z.erase.pushRight a := by cases z <;> rfl
@[simp] theorem erase_left₂ : (z.left₂ a b).erase = z.erase.pushLeft₂ a b := by cases z <;> rfl
@[simp] theorem erase_right₂ : (z.right₂ a b).erase = z.erase.pushRight₂ a b := by cases z <;> rfl
@[simp] theorem erase_finish : z.finish.1 = z.erase.finish := by cases z <;> rfl

theorem size_left : (z.left b).size ≤ z.size+4 := by
  cases z <;> simp [size,left,Guide.pair,triple]; omega
theorem size_right : (z.right a).size ≤ z.size+4 := by
  cases z <;> simp [size,right,Guide.pair,triple]; omega
theorem size_left₂ : (z.left₂ a b).size ≤ z.size+4 := by
  cases z <;> simp [size,left₂,Guide.pair,triple]; omega
theorem size_right₂ : (z.right₂ a b).size ≤ z.size+4 := by
  cases z <;> simp [size,right₂,Guide.pair,triple]; omega
theorem size_finish : z.finish.2.length ≤ z.size+2 := by
  cases z <;> simp [finish,size,Guide.pair]; omega

variable [DecidableEq α] {g : Guide α} {z : Batch α h} {a b : Tree α h}

theorem Valid.left (ok : z.Valid g) (hb : Inner g b) : (z.left b).Valid g := by
  cases z with
  | one => simpa [left,Valid] using build_two ok hb.keep
  | pair => simpa [left,Valid] using build_three ok.1 ok.2 hb.keep

theorem Valid.right (ok : z.Valid g) (ha : Inner g a) : (z.right a).Valid g := by
  cases z with
  | one => exact build_two ha.keep ok
  | pair => exact build_three ha.keep ok.1 ok.2

theorem Valid.left₂ (ok : z.Valid g) (ha : Inner g a) (hb : Inner g b) :
    (z.left₂ a b).Valid g := by
  cases z with
  | one => simpa [left₂,Valid] using build_three ok ha.keep hb.keep
  | pair => exact ⟨build_two ok.1 ok.2,build_two ha.keep hb.keep⟩

theorem Valid.right₂ (ok : z.Valid g) (ha : Inner g a) (hb : Inner g b) :
    (z.right₂ a b).Valid g := by
  cases z with
  | one => exact build_three ha.keep hb.keep ok
  | pair => exact ⟨build_two ha.keep hb.keep,build_two ok.1 ok.2⟩

theorem Valid.finish (ok : z.Valid g) : Builds g z.finish.1.tree z.finish.2 := by
  cases z with
  | one => exact ok
  | pair => exact build_two ok.1 ok.2

end Batch
end RAMLib.Sequence

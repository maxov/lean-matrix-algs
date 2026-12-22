import Algorithms.Matrix.Operator.Family
import Algorithms.Matrix.Operator.Internal.Stack

/-!
# Linear operators with private temporary storage

A plan is uniform in the dimensions and stored data. It has one program,
two space requirements (vector cells and stack words) and a price for each
query. Every existing operator family embeds at zero extra execution cost.
-/
namespace MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

structure Room (w m n p q u v r b temp depth : ℕ) (a : Cells) : Prop
    extends Space w m n p q u a where
  vectors : u+m+temp ≤ v
  sep : v ≤ r
  stack : r+depth ≤ b
  fit : b < 2^w

variable {m n p q u v r b w temp depth : ℕ} {s t d : D} {a : Cells}

def Certified (code : Block) (a : Cells) (temp depth : ℕ) (A : Vec n →ₗ[ℝ] Vec m)
    (price : Vec n → ℕ) : Prop :=
  ∀ {w p q u v r b : ℕ} {s : D} {x : Vec n},
    Args s m n p q u → s.regs 23 = .inl r → Room w m n p q u v r b temp depth a →
    OutputsSlice s.mem p a → Holds s q x →
    ∃ t, ExecWithin w code s t (price x) ∧ Holds t u (A x) ∧
      Preserves s t ∧ Stable s t u v r b

/-- A suffix can be left in place for another view of the same input. -/
theorem Certified.append {code : Block} {A : Vec n →ₗ[ℝ] Vec m} {price : Vec n → ℕ}
    (h : Certified code a temp depth A price) (c : Cells) :
    Certified code (a ++ c) temp depth A price := by
  intro w p q u v r b s x args sp room data vec
  obtain ⟨⟨mat,src,fit⟩,vectors,sep,stack,limit⟩ := room
  rw [List.length_append] at mat
  exact h args sp ⟨⟨by omega,src,fit⟩,vectors,sep,stack,limit⟩ (MatrixAlgorithms.split data).1 vec

structure Plan (F : Shape) extends Storage F where
  action : ∀ {m n}, F m n → Vec n →ₗ[ℝ] Vec m
  cost : ∀ {m n}, F m n → Vec n → ℕ
  temp : ∀ {m n}, F m n → ℕ
  depth : ℕ
  code : Block
  correct : ∀ {m n} (a : F m n),
    Certified code (cells a) (temp a) depth (action a) (cost a)

variable {F G : Shape}

instance : Coe (Plan F) (Storage F) := ⟨Plan.toStorage⟩

def Family.plan (A : Family F) : Plan F where
  cells := A.cells
  inj := @A.inj
  action := A.action
  cost := A.cost
  temp _ := 0
  depth := 0
  code := A.code
  correct := by
    intro m n a w p q u v r b s x args _ room data vec
    obtain ⟨t,run,_,out,keep,rest⟩ := A.correct a args room.toSpace data vec
    obtain ⟨_,hv,sep,stack,_⟩ := room
    exact ⟨t,run,out,keep,fun j hj => rest _ (by omega)⟩

theorem Preserves.shared (h : Preserves s t) : SharedRegs s t := by
  intro i hi
  exact h i (by unfold Live; tauto)

theorem SharedRegs.trans (h : SharedRegs s d) (k : SharedRegs d t) : SharedRegs s t :=
  fun i hi => (k i hi).trans (h i hi)

theorem Stable.trans {l : ℕ} (h : Stable s d u v r b) (k : Stable d t l v r b)
    (le : u ≤ l) : Stable s t u v r b :=
  fun j hj => (k j (by omega)).trans (h j hj)

theorem Stable.holds {l : ℕ} {x : Vec n} (h : Stable s t u v r b)
    (hx : Holds s l x) (le : l+n ≤ u) : Holds t l x :=
  fun i => (h _ (.inl (by omega))).trans (hx i)

theorem Stable.data (h : Stable s t u v r b) (ha : OutputsSlice s.mem p a)
    (le : p+a.length ≤ u) : OutputsSlice t.mem p a :=
  fun i hi => (h _ (.inl (by omega))).trans (ha i hi)

namespace Plan

/-- Two variable length operator representations with one intermediate dimension
and one length word. The consumer never has to scan the first representation. -/
def link (k : ℕ) (a c : Cells) : Cells := .inl k :: .inl a.length :: (a ++ c)

theorem link_inj {k k' : ℕ} {a' c c' : Cells} (eq : link k a c = link k' a' c') :
    k = k' ∧ a = a' ∧ c = c' := by
  simp only [link,List.cons.injEq,Sum.inl.injEq] at eq
  exact ⟨eq.1,List.append_inj eq.2.2 eq.2.1⟩

theorem link_length (k : ℕ) (a c : Cells) :
    (link k a c).length = a.length+c.length+2 := by
  simp [link]

structure Linked (s : D) (p k : ℕ) (a c : Cells) : Prop where
  dim : s.mem p = .inl k
  len : s.mem (p+1) = .inl a.length
  both : OutputsSlice s.mem (p+2) (a ++ c)
  second : OutputsSlice s.mem (p+2+a.length) c

theorem unpack {k : ℕ} {c : Cells} (data : OutputsSlice s.mem p (link k a c)) :
    Linked s p k a c := by
  rw [link,outputsSlice_cons,outputsSlice_cons] at data
  exact ⟨data.1,data.2.1,data.2.2,(MatrixAlgorithms.split data.2.2).2⟩

end Plan
end
end MatrixAlgorithms.Operator

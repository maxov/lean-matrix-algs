import Algorithms.Matrix.Vector.Dot

/-! Compose any matrix-vector implementation with the read-only dot kernel.
The matrix and right operand come first, then the left vector y. The product
buffer starts after all the inputs, and its first cell receives the answer. -/
namespace MatrixAlgorithms.Bilinear
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

structure Input {α : Type} (rows : α → ℕ) where
  a : α
  y : Vec (rows a)

variable {α : Type} {rows : α → ℕ} (e : ValueEncoding real α)

def enc (rows : α → ℕ) : ValueEncoding real (Input rows) :=
  (encProd e vectorEnc).comap (fun b => (b.a,List.ofFn b.y)) (by
    rintro ⟨a,y⟩ ⟨b,z⟩ h
    obtain ⟨rfl, eq⟩ := Prod.mk.inj h
    dsimp only at eq
    rw [List.ofFn_injective eq])

def target (image : (a : α) → Vec (rows a)) (b : Input rows) := dotProduct b.y (image b.a)

def dest (rows : α → ℕ) (a : α) := (e.encode a).length + 1 + rows a

theorem length (b : Input rows) : ((enc e rows).encode b).length = dest e rows b.a := by
  change (e.encode b.a ++ vectorEnc.encode (List.ofFn b.y)).length = _
  rw [List.length_append, vector_length]
  unfold dest
  omega

/-- A product with its register setup for dot. Only the m output cells
may change, so the caller can use any y stored after the right operand. -/
def MatVec (mv : Block) (image : (a : α) → Vec (rows a)) (cost : α → ℕ) : Prop :=
  ∀ (a : α) (w : ℕ) (s : D), s.regs 0 = .inl 0 → OutputsSlice s.mem 0 (e.encode a) →
    dest e rows a + rows a < 2^w →
    ∃ d, ExecWithin w mv s d (cost a) ∧ Bounds d (rows a) ∧
      d.regs 4 = .inl ((e.encode a).length+1) ∧ d.regs 5 = .inl (dest e rows a) ∧
      Holds d (dest e rows a) (image a) ∧ Outside s d (dest e rows a) (rows a)

def program (mv : Block) : Block := .seq mv (.seq dot (.op (.store 5 11)))

def ready (rows : α → ℕ) : Rep real 24 (Input rows) := fun w b s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 ((enc e rows).encode b) ∧
    dest e rows b.a + rows b.a < 2^w

variable {e} {mv : Block} {image : (a : α) → Vec (rows a)} {cost : α → ℕ}

theorem compute (product : MatVec e mv image cost) {w : ℕ} {b : Input rows} {s : D}
    (input : ready e rows w b s) :
    ∃ t, ExecWithin w (program mv) s t (cost b.a + 9 * rows b.a + 5) ∧
      slice 5 encReal w (target image b) t ∧
      Outside s t (dest e rows b.a) (max (rows b.a) 1) := by
  obtain ⟨zero,h,room⟩ := input
  obtain ⟨left, right⟩ := MatrixAlgorithms.split (l := e.encode b.a)
    (r := vectorEnc.encode (List.ofFn b.y)) h
  rw [zero_add, vector_slice] at right
  obtain ⟨d, run, head, yp, dp, out, rest⟩ := product b.a w s zero left room
  have y : Holds d ((e.encode b.a).length + 1) b.y :=
    fun i => (rest _ (Or.inl (by unfold dest; omega))).trans (right.2 i)
  obtain ⟨t, innerRun, acc, keep, mem⟩ := dot_spec head yp dp (by omega : rows b.a < 2^w)
    (by unfold dest at room; omega) room.le y out
  have ptr := (keep 5 (by decide)).trans dp
  have fit : dest e rows b.a < 2^w := by omega
  have store := Exec.store (x := t) (addr := 5) (src := 11) (a := dest e rows b.a) (k := w)
    (by simp [real, model, address, ptr, fit]) (by simp [real, model, admissible, acc])
  refine ⟨_, (run.seq (innerRun.seq store.within)).mono (by omega),
    ⟨dest e rows b.a, ptr, fit, ?_, ?_, ?_⟩, ?_⟩
  · rw [encField_encode, List.length_singleton]; omega
  · simp [OutputsSlice, Data.write, acc, target]
  · simp [admissible]
  · intro i hi
    exact (Function.update_of_ne (by omega : i ≠ dest e rows b.a) _ _).trans
      ((congrFun mem _).trans (rest _ (by omega)))

theorem time (product : MatVec e mv image cost) :
    Realizes (program mv) (ready e rows) (slice 5 encReal) (target image)
      (fun b => cost b.a + 9 * rows b.a + 5)
      (fun s t => ∃ b, OutputsSlice s.mem 0 ((enc e rows).encode b) ∧
        Outside s t (dest e rows b.a) (max (rows b.a) 1)) := by
  intro w b s h
  obtain ⟨t,run,out,rest⟩ := compute product h
  exact ⟨t,run,out,b,h.2.1,rest⟩

theorem work {size : Input rows → ℕ} {c : ℕ} (product : MatVec e mv image cost)
    (pc : (program mv).size < 2^8) (hc : 0 < c)
    (bound : ∀ b : Input rows, cost b.a + 9 * rows b.a + 6 ≤ c * (size b+1)) :
    UniformComputableInO (enc e rows) encReal (target image) size (· + 1)
      (fun b w => Cslib.WordRAM.logWidth 8 (dest e rows b.a) ≤ w) := by
  apply (time product).workAt pc hc _ bound
  intro b w hw _
  have h := (space_of_width hw).2
  exact ⟨rfl, initial_slice _, by unfold dest at *; omega⟩

end
end MatrixAlgorithms.Bilinear

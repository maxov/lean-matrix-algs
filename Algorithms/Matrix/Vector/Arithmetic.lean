import Algorithms.Matrix.Vector.Input

/-! Uniform exact-real programs for addition, diagonal and scalar multiplication, and dot products.
All programs use the same register layout for all vector lengths. -/
namespace MatrixAlgorithms.Vector
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

/-- Preserve the entire memory outside the first vector's data, including its length. -/
def vectorFrame (s t : D) := ∀ n, s.mem 0 = .inl n → Outside s t 1 n

private theorem finish {w n : ℕ} {s t : D} {x z : Vec n} (hs : Ready w n x s)
    (data : Holds t 1 z) (keep : Keep s t) (rest : Outside s t 1 n) :
    slice 0 vectorEnc w (List.ofFn z) t ∧ vectorFrame s t := by
  refine ⟨vector_result ((keep 0 (by decide)).trans hs.zero) (by have := hs.room; omega)
    ((rest 0 (by omega)).trans hs.length) data, ?_⟩
  intro m h
  exact (Sum.inl.inj (hs.length.symm.trans h)) ▸ rest

/-- In-place pointwise pass, including the exact loop count and the live
input relation needed to compose another pass. -/
theorem zip_step {op : Block} {f : ℝ → ℝ → ℝ} {b w : ℕ} {a : PairInput} {s : D}
    (operate : Binary op f b) (h : pairReady w a s) :
    ∃ t, Exec w (update (.seq (pair 4) op)) s t (1+(a.n*(b+9)+2)) ∧
      pairReady w (Pipeline.replace f a) t ∧
      slice 0 vectorEnc w (pointwise f a) t ∧ vectorFrame s t := by
  obtain ⟨hs,right,y,room⟩ := h
  have := hs.room
  obtain ⟨t,run,_,data,keep,rest⟩ := zip_spec operate hs.toBounds hs.left right hs.left
    (by decide) (by omega : 1+a.n ≤ 2^w) (by omega) (by omega) room (by omega) (by omega) hs.values y
  rw [show 4+b+3+2 = b+9 by omega] at run
  refine ⟨t,run,?_,finish hs data keep rest⟩
  exact ⟨⟨⟨(keep 1 (by decide)).trans hs.one,(keep 2 (by decide)).trans hs.len⟩,
    (keep 0 (by decide)).trans hs.zero,(keep 4 (by decide)).trans hs.left,
    (rest 0 (by omega)).trans hs.length,data,hs.room⟩,(keep 5 (by decide)).trans right,
    fun i => (rest (a.n+2+i.val) (by omega)).trans (y i),room⟩

theorem add_step {w : ℕ} {a : PairInput} {s : D} (h : pairReady w a s) :
    ∃ t, Exec w Kernel.add s t (1+(a.n*10+2)) ∧ pairReady w (intermediate a) t ∧
      slice 0 vectorEnc w (sum a) t ∧ vectorFrame s t := by
  exact zip_step (op := .op (.alu .add 8 ![8,9])) (f := (· + ·)) (b := 1)
    (binary_one rfl (fun _ _ _ _ ha hb => exec_add ha hb)) h

theorem add_spec : Realizes Kernel.add pairReady (slice 0 vectorEnc) sum
    (fun a => 1 + (a.n * 10 + 2)) vectorFrame := by
  intro w a s h
  obtain ⟨t,run,_,out⟩ := add_step h
  exact ⟨t,run.within,out⟩

theorem diagonal_spec : Realizes (Kernel.diagonal 4) pairReady (slice 0 vectorEnc) diagonal
    (fun a => 1 + (a.n * 10 + 2)) vectorFrame := by
  rintro w a s ⟨hs, right, y, fit⟩
  have room := hs.room
  obtain ⟨t, run, _, data, keep, rest⟩ := Kernel.diagonal_spec hs.toBounds hs.left right
    hs.left (by decide) (by omega : 1+a.n ≤ 2^w) (by omega) (by omega) fit
    (by omega) (by omega) hs.values y
  exact ⟨t, run.within, finish hs data keep rest⟩

theorem scale_spec : Realizes Kernel.scale scaleReady (slice 0 vectorEnc) scaled
    (fun a => 1 + (a.n * 8 + 2)) vectorFrame := by
  rintro w a s ⟨hs, rate⟩
  have room := hs.room
  obtain ⟨t, run, _, data, keep, rest⟩ := Kernel.scale_spec hs.toBounds hs.left rate
    (by omega : a.n < 2^w) (by omega) hs.values
  exact ⟨t, run.within, finish hs data keep rest⟩

def reducePair (op : Block) : Block :=
  .seq pairSetup (.seq (reduce (.seq (pair 4) op)) (.op (.store 0 11)))

theorem reducePair_time {op : Block} {f : ℝ → ℝ → ℝ} {b : ℕ} (h : Binary op f b) :
    Realizes (reducePair op) (entry pairEnc) (slice 0 encReal) (fun a => ∑ i, f (a.x i) (a.y i))
      (fun a => (b+8)*a.n + 10) (Frame Set.univ {0}) := by
  have kernel : Realizes (reduce (.seq (pair 4) op)) pairReady (scalarRegs 0 11)
      (fun a => ∑ i, f (a.x i) (a.y i)) (fun a => 1 + (1 + (a.n * (4+b+4) + 2)))
      (Frame Set.univ ∅) := by
    rintro w a s ⟨hs, right, y, fit⟩
    have room := hs.room
    obtain ⟨t, run, acc, keep, mem⟩ := reducePair_spec h hs.toBounds hs.left right
      (by omega : a.n < 2^w) (by omega) fit hs.values y
    exact ⟨t, run, ⟨(keep 0 (by decide)).trans hs.zero, acc⟩, ⟨by simp, fun j _ => congrFun mem j⟩⟩
  have proof := pair_start.compFrame (kernel.compFrame (storeScalar 0 11))
  simp only [Set.union_empty, Set.union_self, Set.empty_union, Function.comp_id, id] at proof
  apply proof.mono
  intro a
  rw [show 4+b+4 = b+8 by omega, Nat.mul_comm a.n]
  omega

private theorem pass {s t u : D} (h : Frame Set.univ ∅ s t) (g : vectorFrame t u) :
    vectorFrame s u := by
  intro n hn j hj
  exact (g n (h.mem_eq.symm ▸ hn) j hj).trans (congrFun h.mem_eq j)

def addProgram : Block := .seq pairSetup Kernel.add
def diagonalProgram : Block := .seq pairSetup (Kernel.diagonal 4)
def scaleProgram : Block := .seq scaleSetup Kernel.scale
def dotProgram : Block := .seq pairSetup (.seq Kernel.dot (.op (.store 0 11)))

theorem add_time : Realizes addProgram (entry pairEnc) (slice 0 vectorEnc) sum
    (fun a => 10*a.n + 8) vectorFrame :=
  (pair_start.comp add_spec (fun _ _ _ => pass)).mono (fun a => by simp; omega)

theorem diagonal_time : Realizes diagonalProgram (entry pairEnc) (slice 0 vectorEnc) diagonal
    (fun a => 10*a.n + 8) vectorFrame :=
  (pair_start.comp diagonal_spec (fun _ _ _ => pass)).mono (fun a => by simp; omega)

theorem scale_time : Realizes scaleProgram (entry scaleEnc) (slice 0 vectorEnc) scaled
    (fun a => 8*a.n + 8) vectorFrame :=
  (scale_start.comp scale_spec (fun _ _ _ => pass)).mono (fun a => by simp; omega)

theorem dot_time : Realizes dotProgram (entry pairEnc) (slice 0 encReal) inner
    (fun a => 9*a.n + 10) (Frame Set.univ {0}) :=
  reducePair_time multiply

theorem add_work : RealComputableInO sum (· + 1) PairInput.n :=
  add_time.work (k := 8) (c := 10) (by decide) (by decide) (by decide)
    (entry_init pairEnc PairInput.n) (fun _ => by omega)

theorem diagonal_work : RealComputableInO diagonal (· + 1) PairInput.n :=
  diagonal_time.work (k := 8) (c := 10) (by decide) (by decide) (by decide)
    (entry_init pairEnc PairInput.n) (fun _ => by omega)

theorem scale_work : RealComputableInO scaled (· + 1) ScaleInput.n :=
  scale_time.work (k := 8) (c := 9) (by decide) (by decide) (by decide)
    (entry_init scaleEnc ScaleInput.n) (fun _ => by omega)

theorem dot_work : RealComputableInO inner (· + 1) PairInput.n :=
  dot_time.work (k := 8) (c := 11) (by decide) (by decide) (by decide)
    (entry_init pairEnc PairInput.n) (fun _ => by omega)

end
end MatrixAlgorithms.Vector

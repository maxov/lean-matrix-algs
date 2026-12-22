import Algorithms.Laplacian.Solve.Solver.Iteration
import Algorithms.Laplacian.Solve.Theory.Basic

/-! A prepared correction service for Laplacian refinement. The caller
owns three vectors (iterate, residual, correction). A solver may retain
additional memory across calls and change that memory on each call. -/
namespace GraphAlgorithms
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.Operator Iteration
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

namespace Iteration

def correction (z : Input) := image z + z.n
def workspace (z : Input) := correction z + z.n

structure Buffers (z : Input) (w : ℕ) (s : D) : Prop extends Fixed z w s where
  ans : s.regs 22 = .inl (correction z)
  space : workspace z < 2^w

theorem Buffers.keep {z : Input} {w : ℕ} {s t : D} (h : Buffers z w s)
    (k : Preserves s t) (mem : ∀ i < dest z, t.mem i = s.mem i) :
    Buffers z w t :=
  ⟨h.toFixed.keep (fun i hi _ _ => k i hi) mem,(k 22 (by decide)).trans h.ans,h.space⟩

end Iteration

structure Solver extends Correction where
  prepare : Block
  query : Block
  prepTime : ∀ {n m}, Graph n m → ℕ
  queryTime : ∀ {n m}, Graph n m → ℕ
  scratch : ∀ {n m}, Graph n m → ℕ
  ready : Input → D → Prop
  stable : ∀ {z s t}, ready z s → Outside s t (dest z) (3*z.n) → ready z t
  setup : ∀ {z : Input} {w s}, supports z.G → Buffers z w s →
    workspace z+scratch z.G < 2^w →
    ∃ t, ExecWithin w prepare s t (prepTime z.G) ∧ Preserves s t ∧
      Outside s t (workspace z) (scratch z.G) ∧ ready z t
  call : ∀ {z : Input} {w s}, supports z.G → Buffers z w s →
    workspace z+scratch z.G < 2^w → ready z s → ∀ x v : Vec z.n,
    Holds s (dest z) x → Holds s (image z) (z.G.lap *ᵥ v) →
    ∃ t, ExecWithin w query s t (queryTime z.G) ∧ Preserves s t ∧
      Outside s t (correction z) (z.n+scratch z.G) ∧ ready z t ∧
      Holds t (correction z) (answer z.G (z.G.lap *ᵥ v))

namespace Solver
variable (S : Solver) (z : Input) {s : D} {w : ℕ}

def extent := workspace z + S.scratch z.G

structure Inv (start : D) (w i : ℕ) (s : D) : Prop extends Buffers z w s where
  enough : S.extent z < 2^w
  idx : s.regs 17 = .inl i
  ready : S.ready z s
  current : Holds s (dest z) (S.approx z.G z.x i)
  rest : Outside start s (dest z) (3*z.n+S.scratch z.G)

def init : Block :=
  .seq Iteration.setup <| .seq (.op (.alu .wordAdd 22 ![20,14])) (.seq S.prepare clear)

theorem init_spec (ok : S.supports z.G) (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 (enc.encode z)) (room : S.extent z < 2^w) (fits : z.k < 2^w) :
    ∃ t, ExecWithin w S.init s t (S.prepTime z.G+4*z.n+27) ∧ S.Inv z s w 0 t := by
  have off := offsets z
  have ew : workspace z = image z+z.n+z.n := rfl
  have ec : S.extent z = workspace z+S.scratch z.G := rfl
  obtain ⟨d,start,h,idx,_,_,mem⟩ := setup_spec z zero stored (by omega : image z+z.n < 2^w) fits
  have point := exec_wordAdd (dst := 22) h.img h.rows h.room
  let e := d.set 22 (.inl (correction z))
  have he : Buffers z w e :=
    ⟨⟨⟨h.zero,h.one,h.rows⟩,h.count,h.rhs,h.vec,h.img,h.ret,h.data,h.input,h.room,h.fits⟩,rfl,by omega⟩
  obtain ⟨f,prep,k,frame,ready⟩ := S.setup ok he room
  have hf := he.keep k (fun j hj => frame _ (by omega))
  obtain ⟨t,fill,save,out,rest⟩ := clear_spec z hf.toFixed
  refine ⟨_,(start.within.seq (point.within.seq (prep.seq fill))).mono (by omega),
    hf.keep save (fun j hj => rest _ (by omega)),room,
    (save 17 (by decide)).trans ((k 17 (by decide)).trans idx),
    S.stable ready (fun j hj => rest j (by omega)),out,?_⟩
  intro j hj
  exact (rest _ (by omega)).trans ((frame _ (by omega)).trans (congrFun mem j))

end Solver
end
end GraphAlgorithms

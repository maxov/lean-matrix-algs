import MatrixAlgorithms.MatrixProduct
import MatrixAlgorithms.Inverse
import MatrixAlgorithms.Copy
import RAMLib.Algebraic.Routine
import RAMLib.GenericRAM.Scratch

/-! One inverse, an arbitrary number of right-hand sides. Preparation
overwrites the coefficient entries with the inverse. The following query
is ordinary matrix multiplication and preserves both tables. -/
namespace MatrixAlgorithms.Elimination.Batch
open MatrixAlgorithms.Dense Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

structure Systems extends Square where
  k : ℕ
  B : Mat n k

def Systems.product (a : Systems) : Product := ⟨a.toSquare.table,a.k,a.B⟩
def prepared (a : Systems) : Product := ⟨(invert a.toSquare).table,a.k,a.B⟩
def solutions (a : Systems) := mul (prepared a)

theorem solves (a : Systems) (ok : IsUnit a.A.det) : a.A * (a.A⁻¹ * a.B) = a.B := by
  rw [← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ok,Matrix.one_mul]

def encoding := productEnc.comap Systems.product (by
  rintro ⟨⟨n,A⟩,k,B⟩ ⟨⟨m,C⟩,l,D⟩ e
  simp only [Systems.product,Square.table,Product.mk.injEq,Table.mk.injEq] at e
  obtain ⟨⟨rfl,_,h⟩,rfl,g⟩ := e
  rw [eq_of_heq h,eq_of_heq g])

def ready : Rep real 24 Systems := fun w a s =>
  Product.ready w a.product s ∧ a.product.dest + scratch a.n < 2^w

def position : Block :=
  .seq (.op (.alu .wordMul 2 ![12,12])) <| .seq (.op (.copy 14 12)) (.op (.copy 6 4))

def setup : Block :=
  .seq Product.locate <| .seq position <| .seq inverse <|
  .seq (.op (.copy 4 5)) <| .seq (copy 6) (.op (.const 0 (.word 0)))

def cost (n : ℕ) := invTime n + n*n*7 + 23

def writable (a : Systems) :=
  Set.Ico 3 (3+a.n*a.n) ∪ Set.Ico a.product.dest (a.product.dest + scratch a.n)

variable {w : ℕ} {a : Systems} {s : D}

theorem setup_spec (h : ready w a s) :
    ∃ t, Exec w setup s t (cost a.n) ∧ Product.ready w (prepared a) t ∧
      Frame Set.univ (writable a) s t := by
  obtain ⟨⟨zero,stored,hm,hn,hk,room,fit⟩,extra⟩ := h
  have dest : 3+a.n*a.n+3+a.n*a.k = a.product.dest := rfl
  have space : Space w a.n 3 a.product.dest := ⟨by omega,extra⟩
  have nf := space.fits.1
  have sq := space.fits.2.1
  obtain ⟨left,right⟩ := MatrixAlgorithms.split (l := tableEnc.encode a.product.toTable)
    (r := tableEnc.encode a.product.right) stored
  rw [table_length,zero_add] at right
  obtain ⟨d,loc,h,mem⟩ := Product.locate_spec (a := a.product) zero (table_slice.mp left)
    (table_slice.mp right) hm hn hk room
  have pos : ∃ e, Exec w position d e 3 ∧ Input a.n 3 a.product.dest e ∧ e.mem = s.mem := by
    exact ⟨_,thenDo 2 (exec_wordMul h.inner h.inner nf nf sq) <|
      thenDo 1 (exec_copy (n := a.n) (by exact h.inner) nf)
        (exec_copy (n := a.product.dest) (by exact h.out) (by omega)),
      ⟨⟨h.one,rfl⟩,h.left,rfl,rfl⟩,mem⟩
  obtain ⟨e,move,args,same⟩ := pos
  have data := table_slice.mp left
  obtain ⟨u,run,inv,fr⟩ := inverse_spec (A := a.A) space args
    (fun j => (congrFun same _).trans (data.data j))
  have set := exec_copy (w := w) (dst := 4) inv.mat (by omega)
  have limit := extra
  unfold scratch at limit
  obtain ⟨v,write,_,values,_,rest⟩ := copy_spec (s := u.set 4 (.inl 3)) (p := 3)
    (src := 6) (q := a.product.dest) (z := fun i => .inr (flat a.A⁻¹ i))
    ⟨inv.one,inv.len⟩ rfl inv.inv (by decide) sq (by omega) (by omega) (by omega)
    inv.data (fun _ => rfl)
  have keep : Frame (M := real) Set.univ (writable a) s (v.set 0 (.inl 0)) := by
    refine ⟨by simp,fun j hj => ?_⟩
    simp only [writable,Set.mem_union,Set.mem_Ico] at hj
    exact (rest j (by omega)).trans ((fr j (by omega)).trans (congrFun same j))
  refine ⟨_,?_,⟨rfl,?_,hm,hn,hk,room,fit⟩,keep⟩
  · rw [show cost a.n = 15+(3+(invTime a.n+(1+(1+(a.n*a.n*7+2)+1)))) by unfold cost; omega]
    exact loc.seq (move.seq (run.seq (set.seq (write.seq (exec_word (dst := 0) (Nat.two_pow_pos w))))))
  apply joinSlices (l := tableEnc.encode (prepared a).toTable) (r := tableEnc.encode a.product.right)
  · refine table_slice.mpr ⟨(keep.mem _ ?_).trans data.rows,(keep.mem _ ?_).trans data.cols,
      (keep.mem _ ?_).trans data.len,values⟩ <;> simp [writable] <;> omega
  rw [table_length,zero_add]
  apply keepSlice right
  intro i hi
  rw [table_length] at hi
  change i < 3+a.n*a.k at hi
  apply keep.mem
  change 3+a.n*a.n+i ∉ writable a
  simp only [writable,Set.mem_union,Set.mem_Ico]
  omega

/-- Future queries may use the inverse directly. The materialized result
is outside both input tables. -/
theorem query {b : Product} (h : Product.ready w b s) :
    ∃ t, ExecWithin w Product.program s t b.cost ∧ Product.ready w b t ∧
      slice 16 tableEnc w (Dense.mul b) t ∧ Outside s t b.dest (3+b.m*b.k) := by
  obtain ⟨t,exec,out,rest⟩ := Product.compute h
  refine ⟨_,exec,⟨(Frame.saved exec 0 (by decide)).trans h.1,
    keepSlice h.2.1 ?_,h.2.2⟩,out,rest⟩
  intro i hi
  rw [Product.length] at hi
  exact rest _ (by omega)

/-- The preparation call changes only matrix entries and scratch. -/
def prepare : Routine ready Product.ready prepared where
  code := setup
  cost a := cost a.n
  effect s t := ∃ a, OutputsSlice s.mem 0 (encoding.encode a) ∧ Frame Set.univ (writable a) s t
  call := by
    intro w a s h
    obtain ⟨t,run,out,frame⟩ := setup_spec h
    exact ⟨_,run.within,out,a,h.1.2.1,frame⟩

def solve := prepare.andThen Product.time.routine

def source : Routine.Source ready where
  encoding := encoding
  width a := Cslib.WordRAM.logWidth 8 (a.product.extent + scratch a.n)
  start := by
    intro a w hw fit
    have small : Cslib.WordRAM.logWidth 8 a.product.extent ≤ w := by
      apply le_trans _ hw
      unfold Cslib.WordRAM.logWidth
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right (Nat.le_add_right ..)) _)
    have space := (space_of_width hw).2
    unfold Product.extent at space
    exact ⟨Product.init a.product w small fit,by omega⟩

def target : Routine.Target (r := 24) (slice 16 tableEnc) := Routine.returned 16 tableEnc

def size (a : Systems) := a.n^3 + a.n*a.k*(a.n+1) + 1

theorem time (a : Systems) :
    solve.cost a + 1 =
      48*a.n^3+30*a.n^2+23*a.n+74 + 4*(a.n*a.k) + 20*(a.n*a.k*a.n) := by
  change invTime a.n + a.n*a.n*7 + 23 + (4*(a.n*a.k)+a.n*a.k*a.n*20+32) + 1 = _
  unfold invTime
  ring

theorem work : UniformComputableInO encoding tableEnc solutions size id
    (fun a w => solve.width source a ≤ w) := by
  apply solve.work source target (c := 101) (by decide)
  intro a
  have := cubic_terms a.n
  rw [time]
  unfold id size
  rw [Nat.mul_add (a.n*a.k),Nat.mul_one]
  omega

theorem run (allowed : solve.width source a ≤ w) (fit : InputFits w (encoding.encode a)) :
    ∃ j, ExecutesSlice (M := real) w (solve.code.program 16)
      (.initList (.inl 0) (encoding.encode a)) (tableEnc.encode (solutions a)) j ∧
      j ≤ cost a.n + (prepared a).cost + 1 :=
  solve.run source target allowed fit

end
end MatrixAlgorithms.Elimination.Batch

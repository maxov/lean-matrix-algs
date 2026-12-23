import Algorithms.Matrix.Operator.Internal.Link
import Algorithms.Matrix.Vector.Scalar

/-! Composition, addition and their query prices. The result of each
constructor is a plan, so the constructions can be nested. -/
namespace MatrixAlgorithms.Operator
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

structure Chain (F G : Shape) (m n : ℕ) where
  k : ℕ
  inner : G k n
  outer : F m k

namespace Plan
variable {F G : Shape} (B : Plan F) (A : Plan G)

def copyResult : Block :=
  .seq (.op (.copy 2 14)) <| .seq (.op (.alu .wordAdd 5 ![4,14])) <|
  .seq (.op (.load 7 7)) <| .seq (.op (.alu .wordAdd 5 ![5,7])) (copy 5)

/-- The second call may read a suffix of the first call's data. This
allows two views of one matrix, including the forward and transpose views. -/
theorem compose_spec {m n k tmp tmp' depth depth' : ℕ} {a c : Cells}
    {f g : Block} {A : Vec n →ₗ[ℝ] Vec k} {B : Vec k →ₗ[ℝ] Vec m}
    {T : Vec n → ℕ} {U : Vec k → ℕ}
    (ha : Certified f (a ++ c) tmp depth A T) (hc : Certified g c tmp' depth' B U) :
    Certified (.seq (paired true f g) copyResult) (link k a c)
      (k + max tmp (m+tmp')) (5+max depth depth') (B.comp A)
      (fun x => T x + U (A x) + 7*m + 60) := by
    intro w p q u v r b s x h ptr room data vec
    obtain ⟨d,run,_,out,args,keep,rest⟩ := paired_spec true ha hc
      (A x) rfl (fun _ _ y => y) h ptr room data vec
    obtain ⟨⟨mat,_,_⟩,vectors,sep,stack,fit⟩ := room
    rw [link_length] at mat
    have dim : d.mem p = .inl k := (rest p (by omega)).trans (unpack data).dim
    let e := (((d.set 2 (.inl m)).set 5 (.inl (u+m))).set 7 (.inl k)).set 5 (.inl (u+m+k))
    obtain ⟨t,move,_,answer,regs,frame⟩ := copy_spec (s := e) (p := u) (q := u+m+k) (src := 5)
      (z := fun i => .inr (B (A x) i)) ⟨args.one,rfl⟩ args.dest rfl
      (by decide) (by omega : m < 2^w) (by omega) (by omega) (by omega) out (fun _ => rfl)
    have last : Exec w copyResult d t (4+(1+(m*7+2))) := by
      unfold copyResult
      rw [show 4+(1+(m*7+2)) = 1+(1+(1+(1+(1+(m*7+2))))) by omega]
      exact (exec_copy args.rows (by omega)).seq <|
        (exec_wordAdd (u := u) (v := m) (by exact args.dest) (by exact args.rows) (by omega)).seq <|
        (exec_read (a := p) (v := .inl k) (by exact args.matrix) (by exact dim)
          (by omega) (decide_eq_true (show k < 2^w by omega))).seq <|
        (exec_wordAdd (u := u+m) (v := k) rfl rfl (by omega)).seq move
    refine ⟨t,(run.seq last.within).mono (by dsimp only; omega),answer,
      keep.trans (show Preserves d t from fun i hi => (of_keep regs i hi).trans (by
        have apart : ∀ j : Reg, Live j → j ≠ 2 ∧ j ≠ 5 ∧ j ≠ 7 := by decide +kernel
        simp [e,Data.set,(apart i hi).1,(apart i hi).2.1,(apart i hi).2.2])),?_⟩
    intro i hi
    exact (frame i (by omega)).trans (rest i (by omega))

/-- General rectangular composition. The intermediate dimension is an input
word. Only the two child plans determine the instruction list. -/
def comp : Plan (Chain F G) where
  cells z := link z.k (A.cells z.inner) (B.cells z.outer)
  inj := by
    rintro m n ⟨k,x,y⟩ ⟨j,a,b⟩ eq
    dsimp only at eq
    obtain ⟨rfl,h,g⟩ := link_inj eq
    rw [A.inj h,B.inj g]
  action z := (B.action z.outer).comp (A.action z.inner)
  cost {m _} z x := A.cost z.inner x + B.cost z.outer (A.action z.inner x) + 7*m + 60
  temp {m _} z := z.k + max (A.temp z.inner) (m + B.temp z.outer)
  depth := 5 + max A.depth B.depth
  code := .seq (paired true A.code B.code) copyResult
  correct z := compose_spec (Certified.append (A.correct z.inner) _) (B.correct z.outer)

def addResult : Block :=
  .seq (.op (.copy 2 14)) <| .seq (.op (.alu .wordAdd 7 ![4,14])) <|
  .seq (.op (.alu .wordAdd 5 ![7,14])) (update (.seq (pair 7) Scalar.add.code))

def add (A : Plan G) (B : Plan F) : Plan (fun m n => G m n × F m n) where
  cells {m _} z := link m (A.cells z.1) (B.cells z.2)
  inj := by
    rintro m n ⟨a,c⟩ ⟨a',c'⟩ eq
    dsimp only at eq
    obtain ⟨_,h,g⟩ := link_inj eq
    rw [A.inj h,B.inj g]
  action z := A.action z.1 + B.action z.2
  cost {m _} z x := A.cost z.1 x + B.cost z.2 x + 10*m + 59
  temp {m _} z := m + max (A.temp z.1) (m+B.temp z.2)
  depth := 5 + max A.depth B.depth
  code := .seq (paired false A.code B.code) addResult
  correct := by
    rintro m n ⟨a,c⟩ w p q u v r b s x h ptr room data vec
    obtain ⟨d,run,ax,bx,args,keep,rest⟩ := paired_spec false (Certified.append (A.correct a) _) (B.correct c)
      x rfl (fun _ y _ => y) h ptr room data vec
    obtain ⟨_,vectors,sep,stack,fit⟩ := room
    let e := ((d.set 2 (.inl m)).set 7 (.inl (u+m))).set 5 (.inl (u+m+m))
    obtain ⟨t,sum,_,answer,_,frame⟩ := zip_spec (s := e) (p := u+m) (q := u+m+m)
      (lhs := 7) (out := u) (x := A.action a x) (y := B.action c x) Scalar.add.correct
      ⟨args.one,rfl⟩ rfl rfl args.dest (by decide) (by omega : u+m ≤ 2^w) (by omega)
      (by omega) (by omega) (by omega) (by omega) ax bx
    have last : Exec w addResult d t (1+(1+(1+(1+(m*10+2))))) := by
      unfold addResult
      exact (exec_copy args.rows (by omega)).seq <|
        (exec_wordAdd (u := u) (v := m) (by exact args.dest) (by exact args.rows) (by omega)).seq <|
        (exec_wordAdd (u := u+m) (v := m) rfl (by exact args.rows) (by omega)).seq sum
    refine ⟨t,(run.seq last.within).mono (by dsimp only; omega),answer,
      keep.trans (preserves last.within (by decide)),?_⟩
    intro i hi
    exact (frame i (by omega)).trans (rest i (by omega))

def scaleResult : Block :=
  .seq (.op (.copy 2 14)) (.seq (.op (.load 7 7)) Kernel.scale)

/-- A runtime scalar followed by the operator's own encoding. -/
def scale : Plan (fun m n => ℝ × G m n) where
  cells z := .inr z.1 :: A.cells z.2
  inj := by
    rintro m n ⟨x,a⟩ ⟨y,c⟩ eq
    simp only [List.cons.injEq,Sum.inr.injEq] at eq
    rw [eq.1,A.inj eq.2]
  action z := z.1 • A.action z.2
  cost {m _} z x := A.cost z.2 x + 8*m + 26
  temp z := A.temp z.2
  depth := 5 + A.depth
  code := .seq (Stack.protect (.seq (.op (.alu .wordAdd 7 ![7,1])) A.code)) scaleResult
  correct := by
    rintro m n ⟨c,a⟩ w p q u v r b s x h ptr room data vec
    have space := room.toSpace
    obtain ⟨⟨mat,src,room'⟩,vectors,sep,stack,fit⟩ := room
    change p + ((A.cells a).length + 1) < u at mat
    obtain ⟨scalar,cells⟩ := outputsSlice_cons.mp data
    have scaled : ∃ d, ExecWithin w
        (Stack.protect (.seq (.op (.alu .wordAdd 7 ![7,1])) A.code)) s d
          (1+A.cost a x+20) ∧ Holds d u (A.action a x) ∧
        Args d m n p q u ∧ Preserves s d ∧ Stable s d u v r b := by
      apply Stack.protect_spec h ptr space (by omega) sep (by omega) fit
      intro d args sp mem
      have addr := exec_wordAdd (dst := 7) args.matrix args.one (by omega : p+1 < 2^w)
      have child : Room w m n (p+1) q u v (r+5) b (A.temp a) A.depth (A.cells a) :=
        ⟨⟨by omega,src,room'⟩,vectors,by omega,by omega,fit⟩
      have args' : Args (d.set 7 (.inl (p+1))) m n (p+1) q u :=
        ⟨⟨args.one,args.len⟩,args.zero,args.rows,rfl,args.source,args.dest⟩
      obtain ⟨t,run,out,keep,rest⟩ := A.correct a (x := x) args' sp child
        (fun i hi => (mem _ (by omega)).trans (cells i hi))
        (fun i => (mem _ (by omega)).trans (vec i))
      exact ⟨t,addr.within.seq run,out,((preserves addr.within rfl).trans keep).shared,rest⟩
    obtain ⟨d,run,out,args,keep,rest⟩ := scaled
    have val : d.mem p = .inr c := (rest p (by omega)).trans scalar
    let e := (d.set 2 (.inl m)).set 7 (.inr c)
    obtain ⟨t,scale,_,answer,_,frame⟩ := scale_spec (s := e) (p := u) (x := A.action a x)
      (c := c) ⟨args.one,rfl⟩ args.dest rfl (by omega : m < 2^w) room'.le out
    have last : Exec w scaleResult d t (1+(1+(1+(m*8+2)))) := by
      unfold scaleResult
      exact thenDo _ (exec_copy args.rows (by omega)) <|
        thenDo _ (exec_read (a := p) (v := .inr c) args.matrix val (by omega) rfl) scale
    refine ⟨t,(run.seq last.within).mono (by dsimp only; omega),answer,
      keep.trans (preserves last.within (by decide)),?_⟩
    intro i hi
    exact (frame i (by omega)).trans (rest i hi)

/-- Add a runtime multiple of the identity. -/
def shift := A.add Operator.unit.plan.scale

end Plan
end
end MatrixAlgorithms.Operator

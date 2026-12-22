module

public import Algorithms.Machine.RAM.Routine
public import Algorithms.Machine.Algebraic.Function

/-! Export a linked routine as a uniform algorithm. The source provides
the width needed for its memory convention. The assembled code determines
the remaining label width. Both are independent of the running time. -/
@[expose] public section
namespace RAMLib.Routine
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r : ℕ} {α β : Type*}

structure Source (A : Rep (model K less) r α) where
  encoding : ValueEncoding (model K less) α
  width : α → ℕ
  start : ∀ a w, width a ≤ w → InputFits w (encoding.encode a) →
    A w a (State.initList (M := model K less) (.inl 0) (encoding.encode a)).data

structure Target (B : Rep (model K less) r β) where
  encoding : ValueEncoding (model K less) β
  ret : Fin r
  read : ∀ w b t, B w b t → Algebraic.slice ret encoding w b t

def returned (ret : Fin r) (enc : ValueEncoding (model K less) β) : Target (Algebraic.slice ret enc) :=
  ⟨enc,ret,fun _ _ _ => id⟩

variable {A : Rep (model K less) r α} {B : Rep (model K less) r β} {f : α → β}
    (p : Routine A B f) (src : Source A) (dst : Target B)

def width (a : α) := max (src.width a) (Nat.log 2 p.code.size + 1)

theorem run {a : α} {w : ℕ} (large : p.width src a ≤ w)
    (fit : InputFits w (src.encoding.encode a)) :
    ∃ j, ExecutesSlice (M := model K less) w (p.code.program dst.ret)
      (.initList (.inl 0) (src.encoding.encode a)) (dst.encoding.encode (f a)) j ∧ j ≤ p.cost a+1 := by
  obtain ⟨init,pc⟩ := max_le_iff.mp large
  obtain ⟨t,⟨j,budget,exec⟩,out,_⟩ := p.call _ _ _ (src.start a w init fit)
  have labels := lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by decide : 1 < 2) p.code.size)
    (Nat.pow_le_pow_right (by decide) pc)
  exact ⟨_,(dst.read w _ t out).halt exec labels,Nat.add_le_add_right budget 1⟩

theorem uniform :
    UniformComputableInTime src.encoding dst.encoding f
      (fun a _ => p.cost a+1) (fun a w => p.width src a ≤ w) :=
  ⟨r,p.code.program dst.ret,fun a _ =>
    ⟨InputFits.exists_ge _ _,f a,rfl,fun _ large fit => p.run src dst large fit⟩⟩

theorem work {size : α → ℕ} {g : ℕ → ℕ} {c : ℕ} (pos : 0 < c)
    (bound : ∀ x, p.cost x + 1 ≤ c * g (size x)) :
    UniformComputableInO src.encoding dst.encoding f size g (fun a w => p.width src a ≤ w) :=
  ⟨_,p.uniform src dst,c,0,pos,fun x _ _ _ _ _ => bound x⟩

end RAMLib.Routine

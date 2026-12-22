import Algorithms.Laplacian.Factor.Common.Packing
import Algorithms.Laplacian.Execution.Plan
import Algorithms.Laplacian.Variants.Grid.Input

/-! Start from an encoded Laplacian problem. Reuse the parameter header
and the address calculation of the compact word implementation with an
empty word buffer. Save the radix before initializing the pool. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Exact
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic RAMLib.Online MatrixAlgorithms.SparseFactor
open Refinement (Problem cache)
open Laplacian (problem prepTime)
open Radix (layout)
noncomputable section
variable {n m r p : ℕ} {G : Graph n m} {b : Vec n} {src : Online.Source} {s : D} {a : Problem}

def install : Block :=
  .seq (.op (.alu .wordSub 8 ![17,1])) (storeAt 7 9 8 0)

def configure : Block := .seq Radix.beginRows (.seq Stream.pointers install)

theorem configure_spec (zero : s.regs 0 = .inl 0) (sys : OutputsSlice s.mem 0 (Refinement.enc.encode a))
    (num : s.mem (cache a) = .inl r) (alpha : s.mem (cache a+1) = .inl (2^src.bits))
    (empty : s.mem (cache a+1+1) = .inl 0)
    (hw : Cslib.WordRAM.logWidth 8 (volume a.n a.m r) ≤ src.width) :
    ∃ t, Exec src.width configure s t 62 ∧ t.regs 0 = .inl 0 ∧
      OutputsSlice t.mem 0 (Refinement.enc.encode a) ∧
      t.mem (cache a) = .inl r ∧ ReadyRadix src (layout a r) t := by
  let x := layout a r
  have eq := x.layout
  obtain ⟨wide,old,fit,_⟩ := Radix.space a r hw
  obtain ⟨y,run,hy,_,base,my⟩ := Radix.begin_spec zero sys num wide old fit
  obtain ⟨off,room⟩ := Stream.address a r
  have empty' : y.mem (Stream.first (layout a r)) = .inl 0 := by rw [my,off,empty]
  obtain ⟨z,set,hz,_,mz⟩ := Stream.pointers_spec hy base room off.symm
    ((congrFun my _).trans alpha) empty' src.fits (Nat.zero_le _) fit
  change x.high < 2^src.width at fit
  have addr : x.tickets = Radix.place a r+1+1 := rfl
  unfold Radix.place at addr
  let v := z.set 8 (.inl (x.pool-1))
  let t := (v.set 9 (.inl (x.pool-1+0))).write (x.pool-1+0) (.inl (2^src.bits))
  have save : Exec src.width install z t 3 :=
    thenDo 2 (exec_wordSub (i := x.pool) hz.pivots hz.one (by omega) (by omega)) <|
    exec_storeWordAt (s := v) (a := x.pool-1) (i := 0) (j := 2^src.bits)
      rfl (by exact hz.zero) (by omega) (by decide) (by exact hz.alphabet) src.fits
  have mem (i) (hi : i ≤ cache a) : t.mem i = s.mem i :=
    (Function.update_of_ne (show i ≠ x.pool-1+0 by omega) _ _).trans
      ((congrFun mz _).trans (congrFun my _))
  refine ⟨t,run.seq (set.seq save),hz.zero,keepSlice sys ?_,(mem _ le_rfl).trans num,?_⟩
  · intro i hi; rw [Refinement.size] at hi; exact mem _ (by omega)
  exact Function.update_self ..

def prepare : Block := .seq Laplacian.prepare configure
def input (G : Graph n m) (b : Vec n) (p r R : ℕ) := Stream.front G b p r R 0

theorem prepare_spec (zero : s.regs 0 = .inl 0)
    (data : OutputsSlice s.mem 0 (input G b p r (2^src.bits)))
    (hw : Cslib.WordRAM.logWidth 8 (volume n m r) ≤ src.width) :
    let a := problem G b p
    ∃ t, Exec src.width prepare s t (prepTime n+62) ∧ t.regs 0 = .inl 0 ∧
      OutputsSlice t.mem 0 (Refinement.enc.encode a) ∧
      t.mem (cache a) = .inl r ∧ ReadyRadix src (layout a r) t := by
  let a := problem G b p
  let x := layout a r
  have fit : x.high < 2^src.width := (Radix.space a r hw).2.2.1
  have eq := x.layout
  have off : x.tickets = cache a+(n+1)*((m+n)*r)+(n+1)*((m+n)*r)+1+1 := rfl
  have size : cache a = COO.width m+n+1+n+1 := rfl
  unfold input Stream.front at data
  rw [List.append_assoc,List.append_assoc] at data
  obtain ⟨y,pre,zy,out⟩ := Laplacian.prepare_cells G zero data (by omega : COO.width m+n < 2^src.width)
  rw [← List.append_assoc,← List.append_assoc] at out
  obtain ⟨sys,suffix⟩ := MatrixAlgorithms.split (l := Refinement.enc.encode a)
    (r := [.inl r,.inl (2^src.bits),.inl 0]) out
  rw [Refinement.size,zero_add,outputsSlice_cons,outputsSlice_cons,outputsSlice_cons] at suffix
  obtain ⟨t,run,output⟩ := configure_spec (src := src) zy sys suffix.1 suffix.2.1 suffix.2.2.1 hw
  exact ⟨t,pre.seq run,output⟩

end
end GraphAlgorithms.Elim.Incidence.Machine.Exact

module
public import Algorithms.Machine.Record.Basic

/-! Pop a fixed record into a list of registers. The last field is read
first, so no temporary cursor or separate pointer reset is needed. -/
@[expose] public section
namespace RAMLib.Algebraic.Record
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {K : Type*} [Field K] [DecidableEq K] {less : K → K → Option Bool}
    {r w p : ℕ} {s : Data (model K less) r} {ptr one : Fin r}
    {vs : List (ℕ ⊕ K)}

def pop (ptr one : Fin r) : List (Fin r) → Code (model K less) r
  | [] => .skip
  | i::is => .seq (pop ptr one is)
    (.seq (.op (.alu .wordSub ptr ![ptr,one])) (.op (.load i ptr)))

theorem pop_spec (is : List (Fin r)) (hp : s.regs ptr = .inl (p+is.length))
    (ho : s.regs one = .inl 1) (sep : one ≠ ptr) (free : ptr ∉ is)
    (fixed : one ∉ is) (nd : is.Nodup) (fit : p+is.length < 2^w)
    (len : vs.length = is.length) (src : Packed s p vs) (valid : Valid w vs) :
    ∃ t, Exec w (pop ptr one is) s t (2*is.length) ∧
      t.regs ptr = .inl p ∧ is.map t.regs = vs ∧
      (∀ j, j ≠ ptr → j ∉ is → t.regs j = s.regs j) ∧ t.mem = s.mem := by
  induction is generalizing p vs with
  | nil =>
    exact ⟨s,.skip,hp,(List.eq_nil_of_length_eq_zero len).symm,fun _ _ _ => rfl,rfl⟩
  | cons i is ih =>
    cases vs with
    | nil => simp at len
    | cons v vs =>
      simp only [List.mem_cons,not_or,List.nodup_cons,List.length_cons,Nat.succ.injEq]
        at free fixed nd len hp fit
      obtain ⟨u,e,last,out,keep,mem⟩ := ih (p := p+1) (vs := vs)
        (by rw [hp,show p+(is.length+1) = p+1+is.length by omega])
        free.2 fixed.2 nd.2 (by omega) len src.2 (fun x hx => valid x (.tail _ hx))
      have back := exec_wordSub (dst := ptr) last ((keep one sep fixed.2).trans ho)
        (by omega : p+1 < 2^w) (by omega)
      let d := u.set ptr (.inl p)
      have load := exec_read (dst := i) (v := v) (show d.regs ptr = .inl p by simp [d,Data.set])
        ((congrFun mem p).trans src.1) (by omega : p < 2^w) (valid v (.head _))
      rw [List.length_cons,show 2*(is.length+1) = 2*is.length+(1+1) by omega]
      refine ⟨d.set i v,e.seq (back.seq load),by simp [d,Data.set,free.1],?_,?_,mem⟩
      · rw [List.map_cons,← out]
        simp only [Data.set,Function.update_self,List.cons.injEq,true_and]
        apply List.map_congr_left
        intro j hj
        have np : j ≠ ptr := by rintro rfl; exact free.2 hj
        have ni : j ≠ i := by rintro rfl; exact nd.1 hj
        simp [d,Data.set,ni,np]
      · intro j hj nj
        have ne : j ≠ i := by rintro rfl; exact nj (.head _)
        simp [d,Data.set,hj,ne,keep j hj (fun h => nj (.tail _ h))]

end RAMLib.Algebraic.Record

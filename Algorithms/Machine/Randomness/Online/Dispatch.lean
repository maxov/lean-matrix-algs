module
public import Algorithms.Machine.Randomness.Online.Assembly
public import Algorithms.Machine.Algebraic.Scan
public import Algorithms.Machine.Algebraic.Arithmetic

/-! Select one of finitely many online blocks from a computed word.
The selector changes just one scratch register. Its entry and exit
paths are deterministic, irrespective of what the chosen block draws. -/
@[expose] public section
namespace RAMLib.Online.Flat
open RAMLib.Algebraic Cslib.GenericRAM.Algebraic Relation
noncomputable section
variable {r pc k n : ℕ} {s : Source} {p : Program r} {x : Data r} {key tmp : Fin r}
    {f : ℕ → Block r}

def Block.dispatch (key tmp : Fin r) (f : ℕ → Block r) : ℕ → Block r
  | 0 => f 0
  | n+1 => .seq (.cpu (.op (.const tmp (.word (n+1)))))
      (.branch (belowLength key tmp) (dispatch key tmp f n) (f (n+1)))

theorem Block.dispatch_size {u : ℕ} (size : ∀ i ≤ n, (f i).size ≤ u) :
    (Block.dispatch key tmp f n).size ≤ (n+1)*u+3*n := by
  induction n with
  | zero => simpa [dispatch] using size 0 le_rfl
  | succ n ih =>
    have le := ih fun i hi => size i (by omega)
    have last := size (n+1) le_rfl
    rw [dispatch,Block.size,Block.size,Block.size,Nat.succ_mul]
    change 1 + _ ≤ _
    omega

theorem Placed.dispatch (place : Placed s p pc (Block.dispatch key tmp f n))
    (ne : key ≠ tmp) (value : x.regs key = .inl k) (le : k ≤ n) (fit : n < 2^s.width) :
    ∃ a y i j, Placed s p a (f k) ∧ (∀ r, r ≠ tmp → y.regs r = x.regs r) ∧ y.mem = x.mem ∧
      Path s p (pc,x) (a,y) i ∧
      (∀ z, Path s p (a+(f k).size,z) (pc+(Block.dispatch key tmp f n).size,z) j) ∧
      i+j ≤ 2*n+1 := by
  induction n generalizing pc x with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero le
    exact ⟨pc,x,0,0,place,fun _ _ => rfl,rfl,.refl _,fun _ => .refl _,by decide⟩
  | succ n ih =>
    rw [Block.dispatch] at place ⊢
    let y := x.set tmp (.inl (n+1))
    have init : Path s p (pc,x) (pc+1,y) 1 := place.left.cpu (exec_word fit)
    have same (r) (h : r ≠ tmp) : y.regs r = x.regs r := by simp [y,Cslib.GenericRAM.Data.set,h]
    have hkey := (same key ne).trans value
    have guard := wordLt_eval (idx := key) (len := tmp) (s := y) (le.trans_lt fit) fit hkey (by simp [y,Cslib.GenericRAM.Data.set])
    by_cases lt : k < n+1
    · have jump : Path s p (pc+1,y) (pc+1+(f (n+1)).size+2,y) 1 :=
        .single (place.right.take (guard.trans (by simp [lt])))
      obtain ⟨a,z,i,j,sub,regs,mem,before,after,cost⟩ :=
        ih place.right.yes hkey (by omega) (by omega)
      refine ⟨a,z,1+1+i,j,sub,fun r h => (regs r h).trans (same r h),mem,
        (init.trans jump).trans before,?_,by omega⟩
      intro v
      simpa only [Block.size,Cslib.Program.Code.size,Nat.add_assoc,add_comm 2] using after v
    have eq : k = n+1 := by omega
    subst k
    have jump : Path s p (pc+1,y) (pc+1+1,y) 1 :=
      .single (place.right.skip (guard.trans (by simp)))
    refine ⟨_,y,1+1,1,place.right.no,same,rfl,init.trans jump,?_,by omega⟩
    intro v
    rw [Block.size,Block.size,← Nat.add_assoc]
    exact .single place.right.past

end
end RAMLib.Online.Flat

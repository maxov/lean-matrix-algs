import Algorithms.Laplacian.Schur.Theory.Packed
import Algorithms.Matrix.RowMajor.RankOne
import Algorithms.Matrix.Core.Copy

namespace GraphAlgorithms.Schur.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n w p q r c v : ℕ} {s t : D} {A : Mat n} {k i : Fin n} {l : List (Edit n)}

/-- Work from the old matrix at p, through a temporary matrix and column.
A zero pivot is permitted. The corresponding row and column vanish. -/
abbrev tmp (p n : ℕ) := p+n*n
abbrev column (p n : ℕ) := tmp p n+n*n
abbrev finish (p n : ℕ) := column p n+n

def mult (A : Mat n) (k : Fin n) : Vec n := fun i => -A i k / A k k

theorem step_entry (A : Mat n) (k : Fin n) (j : Fin (n*n)) :
    Dense.flat (schur A k) j =
      Dense.flat A j + mult A k j.divNat * A k j.modNat := by
  simp [Dense.flat,schur,mult,neg_div,sub_eq_add_neg]

structure Row (n p : ℕ) (s : D) : Prop extends Bounds s (n*n) where
  src : s.regs 6 = .inl p
  dim : s.regs 14 = .inl n
  vec : s.regs 18 = .inl (column p n)
  temp : s.regs 19 = .inl (tmp p n)

theorem Row.keep (h : Row n p s) (keep : ∀ j, Protected j → j ≠ 4 → j ≠ 17 →
    j ≠ 16 → j ≠ 21 → j ≠ 22 → t.regs j = s.regs j) : Row n p t := by
  obtain ⟨⟨one,len⟩,src,dim,vec,temp⟩ := h
  constructor
  · constructor <;> rw [keep] <;> first | assumption | decide
  all_goals rw [keep] <;> first | assumption | decide

def adjust : Block := .seq (.op (.alu .wordDiv 9 ![3,14])) <|
  .seq (loadAt 8 10 18 9) Dense.addRow

theorem adjust_spec (h : Row n p s) (idx : s.regs 17 = .inl k.val)
    (out : s.regs 4 = .inl (tmp p n)) (data : Holds s p (Dense.flat A))
    (coeff : Holds s (column p n) (mult A k)) (room : finish p n < 2^w) :
    ∃ t, Exec w (update adjust) s t (1+(n*n*17+2)) ∧
      Writes w (update adjust) s (tmp p n) (n*n) ∧
      Holds t (tmp p n) (Dense.flat (schur A k)) ∧ Keep s t ∧ Outside s t (tmp p n) (n*n) := by
  have m : tmp p n = p+n*n := rfl
  have c : column p n = tmp p n+n*n := rfl
  unfold finish at room
  apply update_spec (b := 12) h.toBounds out (by omega) (by omega) rfl
  intro l d g
  let i := l.divNat
  have dim := (g.keep 14 (by decide)).trans h.dim
  have whereCol := (g.keep 18 (by decide)).trans h.vec
  have div := exec_wordDiv (dst := 9) g.idx dim
    (by omega : l.val < 2^w) (by omega) (Nat.zero_lt_of_lt k.isLt)
  have read := exec_loadFieldAt (s := d.set 9 (.inl i.val)) (dst := 8) (tmp := 10)
    (base := 18) (index := 9) (a := column p n) (i := i.val) whereCol rfl
    (by omega : column p n+i.val < 2^w) ((g.rest _ (by omega)).trans (coeff i))
  let u := ((d.set 9 (.inl i.val)).set 10 (.inl (column p n+i.val))).set 8 (.inr (mult A k i))
  have keep : Keep d u := by
    intro j hj
    obtain ⟨_,b,f,z,_⟩ := protected_ne hj
    simp [u,Data.set,b,f,z]
  have live := Keep.trans g.keep keep
  obtain ⟨t,run,val,cur,regs,mem⟩ := Dense.addRow_spec (s := u) l g.idx dim
    ((live 6 (by decide)).trans h.src) ((live 17 (by decide)).trans idx) (z := mult A k i) rfl
    (A := A) (fun j => (g.rest _ (by omega)).trans (data j)) (by omega : p+n*n < 2^w)
  rw [step_entry]
  exact ⟨_,div.seq (read.seq run),val,cur,keep.trans regs,mem⟩

/-- Preserve the eliminated diagonal entry for the pivot array. -/
theorem restore (h : Network A) (k : Fin n)
    (data : Holds s q (Dense.flat (schur A k))) :
    Holds (s.write (q+(k.val+n*k.val)) (.inr (A k k))) q (Dense.flat (separate A k)) := by
  intro l
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective l
  rw [Dense.flat_apply]
  by_cases e : (i,j) = (k,k)
  · obtain ⟨hi,hj⟩ := Prod.mk.inj e
    subst i j
    change (s.write _ _).mem (q+(k.val+n*k.val)) = _
    simp [Data.write,separate]
  have diff : (finProdFinEquiv (i,j)).val ≠ k.val+n*k.val :=
    fun eq => e (finProdFinEquiv.injective (Fin.ext eq))
  simp only [Data.write,Function.update_of_ne
    (show q+(finProdFinEquiv (i,j)).val ≠ q+(k.val+n*k.val) by omega),data _,Dense.flat_apply]
  by_cases ik : i = k
  · subst i
    have jk : j ≠ k := fun eq => e (by rw [eq])
    simp [separate,schur_zero h,jk]
  simp [separate,ik]

def replace : Block := .seq (.op (.copy 4 19)) <| .seq (update adjust) <|
  .seq (storeAt 21 10 4 22) <| .seq (.op (.copy 4 6)) (copy 19)

theorem replace_spec (net : Network A) (h : Row n p s) (idx : s.regs 17 = .inl k.val)
    (pivot : s.regs 21 = .inr (A k k)) (off : s.regs 22 = .inl (k.val+n*k.val))
    (data : Holds s p (Dense.flat A)) (coeff : Holds s (column p n) (mult A k))
    (room : finish p n < 2^w) :
    ∃ t, Exec w replace s t (24*(n*n)+10) ∧ Holds t p (Dense.flat (separate A k)) ∧
      (∀ j, Protected j → j ≠ 4 → t.regs j = s.regs j) ∧ Outside s t p (2*(n*n)) := by
  have m : tmp p n = p+n*n := rfl
  have c : column p n = tmp p n+n*n := rfl
  unfold finish at room
  have bound := Dense.offset_lt k k
  have init := exec_copy (dst := 4) h.temp (by omega : tmp p n < 2^w)
  let d := s.set 4 (.inl (tmp p n))
  have hd : Row n p d := h.keep fun j _ ne _ _ _ _ => Function.update_of_ne ne _ _
  obtain ⟨u,run,_,tab,keep,mem⟩ := adjust_spec hd idx rfl data coeff room
  have base : u.regs 4 = .inl (tmp p n) := (keep 4 (by decide)).trans rfl
  have store := exec_storeFieldAt (tmp := 10) base ((keep 22 (by decide)).trans off)
    (by omega : tmp p n+(k.val+n*k.val) < 2^w) (by decide : (21 : Reg) ≠ 10)
    ((keep 21 (by decide)).trans pivot)
  let a := tmp p n+(k.val+n*k.val)
  let e := (u.set 10 (.inl a)).write a (.inr (A k k))
  have out : Holds e (tmp p n) (Dense.flat (separate A k)) :=
    restore (s := u.set 10 (.inl a)) net k tab
  have dest := exec_copy (s := e) (dst := 4) (a := 6) (n := p)
    ((keep 6 (by decide)).trans h.src) (by omega : p < 2^w)
  let f := e.set 4 (.inl p)
  have b : Bounds f (n*n) :=
    ⟨(keep 1 (by decide)).trans h.one,(keep 2 (by decide)).trans h.len⟩
  have src : f.regs 19 = .inl (tmp p n) := (keep 19 (by decide)).trans h.temp
  obtain ⟨t,back,_,written,saved,frame⟩ := copy_spec
    (z := fun l => .inr (Dense.flat (separate A k) l)) (p := p) b rfl src (by decide)
    (by omega : n*n < 2^w) (by omega) (by omega) (Or.inr (by omega)) out (fun _ => rfl)
  refine ⟨t,?_,written,?_,?_⟩
  · rw [show 24*(n*n)+10 = 1+((1+(n*n*17+2))+(2+(1+(1+(n*n*7+2))))) by omega]
    exact init.seq (run.seq (store.seq (dest.seq back)))
  · intro j hj ne
    have n10 := (protected_ne hj).2.2.2.1
    rw [saved j hj]
    simp [f,e,d,Data.set,Data.write,ne,n10,keep j hj]
  · intro j hj
    rw [frame _ (by omega)]
    have ne : j ≠ a := by unfold a; omega
    simpa only [d,f,e,Data.set,Data.write,Function.update_of_ne ne] using mem j (by omega)

end
end GraphAlgorithms.Schur.Machine

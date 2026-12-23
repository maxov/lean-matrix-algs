import Applications.Cut.Nonuniform.Gram.Stack

/-! Process the vertices in numerical order with one fixed loop.
A digit bound is sufficient to justify every stack and scratch address. -/
namespace SC.GramRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.Scores (Q Block)
open MatrixAlgorithms.Dense

variable {n m w i p j k t l : ℕ} {s a b : Scores.State} {A : Fin n → Fin n → ℚ}
    {x : Fin n} {q : ℚ} {v : Fin n → ℚ}

def loop : Block := .loop (belowLength 3 2) stage

def remaining (rows : List (Fin n)) (A : Fin n → Fin n → ℚ) :=
  Eliminate.eliminate (List.finRange n) rows A

theorem order {rows : List (Fin n)} (e : (List.finRange n).drop i = x :: rows) :
    x.val = i ∧ (List.finRange n).drop (i+1) = rows := by
  have h : ((List.finRange n).drop i)[0]? = some x := by simp [e]
  rw [List.getElem?_drop, Nat.add_zero] at h
  exact ⟨by
    obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp h
    rw [← eq]
    simp,by rw [← List.drop_drop,e]; rfl⟩

theorem loop_spec (rows : List (Fin n)) (h : Header s n i) (data : TableAt s w A)
    (ptr : s.regs 8 = .inl p) (used : s.regs 9 = .inl j) (fit : p < 2^w)
    (enum : (List.finRange n).drop i = rows) (len : i+rows.length = n)
    (pos : 0 < k) (bound : maxPivotDigits rows A ≤ k)
    (space : floorPtr n k + (remaining rows A).1*n ≤ p)
    (count : j+(remaining rows A).1 < 2^w) :
    let F := remaining rows A
    ∃ a, ExecWithin w loop s a (rows.length*(stageCost n k+2)+2) ∧
      Header a n n ∧ a.regs 8 = .inl (p-F.1*n) ∧ a.regs 9 = .inl (j+F.1) ∧
      Stack a (p-F.1*n) F ∧ ∀ u, p ≤ u → a.mem u = s.mem u := by
  have hn : n < 2^w := by unfold floorPtr scratch at space; omega
  induction rows generalizing A i p j s with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at len
    subst i
    have test := (belowLength_eval hn le_rfl h.idx h.dim).trans (show _ = some false by simp)
    simp only [remaining,Eliminate.eliminate,List.length_nil,zero_mul,Nat.zero_add,
      Nat.sub_zero,Nat.add_zero]
    exact ⟨s,(show Exec w loop s s 2 from .loop_exit test).within,h,ptr,used,
      fun u => Fin.elim0 u,fun _ _ => rfl⟩
  | cons x rows ih =>
    obtain ⟨rfl,tail⟩ := order enum
    obtain ⟨depth,smaller⟩ := sizes pos bound
    have eq : remaining (x :: rows) A = attach A x (remaining rows (residual A x)) := expand _ _
    rw [eq] at space count ⊢
    let F := remaining rows (residual A x)
    let m := (vec (coeff A x)).1
    change floorPtr n k+(F.1+m)*n ≤ p at space
    change j+(F.1+m) < 2^w at count
    rw [Nat.add_mul] at space
    obtain ⟨b,run,hb,db,pb,jb,blockOut,keep⟩ := stage_spec h data ptr used fit depth
      (show floorPtr n k+m*n ≤ p by omega) (show j+m < 2^w by omega)
    have len' : x.val+1+rows.length = n := by rw [List.length_cons] at len; omega
    obtain ⟨a,rest,ha,pa,ja,left,other⟩ := ih hb db pb jb ((Nat.sub_le p _ |>.trans_lt fit)) tail len' smaller (show floorPtr n k+F.1*n ≤ p-m*n by omega)
      (show j+m+F.1 < 2^w by omega)
    have here : (p-m*n-F.1*n)+F.1*n = p-m*n := by omega
    have right : ArrayAt a w ((p-m*n-F.1*n)+F.1*n) (block A x) := by
      rw [here]
      exact ⟨blockOut.fit,fun u => (other _ (Nat.le_add_right _ _)).trans (blockOut.cell u)⟩
    have guard := (belowLength_eval hn x.isLt.le h.idx h.dim).trans
      (show _ = some true by simp [x.isLt])
    rw [List.length_cons,Nat.succ_mul,show rows.length*(stageCost n k+2)+(stageCost n k+2)+2 =
      stageCost n k+(rows.length*(stageCost n k+2)+2)+2 by omega]
    have off : p-(F.1+m)*n = p-m*n-F.1*n := by rw [Nat.add_mul]; omega
    change ∃ a, _ ∧ Header a n n ∧ a.regs 8 = .inl (p-(F.1+m)*n) ∧
      a.regs 9 = .inl (j+(F.1+m)) ∧ Stack a (p-(F.1+m)*n) (attach A x F) ∧ _
    rw [off,show j+(F.1+m) = j+m+F.1 by omega]
    exact ⟨a,.loop_iter guard run rest,ha,pa,ja,stack_join left right,
      fun u hu => (other u ((Nat.sub_le _ _).trans hu)).trans (keep u hu)⟩

end SC.GramRAM

import Applications.Cut.Uniform.SparseTests.Owners.Boundary
import Applications.Cut.Uniform.SparseTests.Owners.Minimum

/-! Initialize the game from live owner data. Put the size histogram
immediately after the sums and overwrite the boundary entries with scores.
The sentinel gets its own bucket and never participates in the minimum. -/
noncomputable section
namespace UniformCut.SparseTests.Owners
open MatrixAlgorithms MatrixAlgorithms.Kernel RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {w v b n m k q r : ℕ} {s : D} {f : Fin k → Fin n → Option (Fin q)}

def countStart (n m k : ℕ) : Block :=
  .seq (.op (.copy 4 13)) <| .seq (.op (.const 2 (.word (k*n)))) <|
  .seq (.op (.const 7 (.word (table m)))) <| .seq (.op (.alu .wordAdd 14 ![17,1])) <|
  .seq (.op (.const 15 (.word n))) (.op (.alu .toField 12 ![15]))

def countLabels (n m k : ℕ) : Block := .seq (countStart n m k) histogram

theorem countLabels_spec (one : s.regs 1 = .inl 1) (num : s.regs 17 = .inl q)
    (cur : s.regs 13 = .inl r) (labels : Indices s (table m) (flat f))
    (dim : n < 2^w) (safe : start n m k ≤ r) (room : r+(q+1) < 2^w) :
    ∃ t, Exec w (countLabels n m k) s t (4*(q+1)+k*n*10+13) ∧ Holds t r (sizes f) ∧
      t.regs 1 = .inl 1 ∧ t.regs 17 = .inl q ∧ t.regs 4 = .inl r ∧ t.regs 12 = .inr (n:ℝ) ∧
      Outside s t r (q+1) := by
  unfold start at safe
  have prep : ∃ d, Exec w (countStart n m k) s d 6 ∧ Bounds d (k*n) ∧
      d.regs 4 = .inl r ∧ d.regs 13 = .inl r ∧ d.regs 14 = .inl (q+1) ∧
      d.regs 7 = .inl (table m) ∧ d.regs 12 = .inr (n:ℝ) ∧ d.regs 17 = .inl q ∧
      d.mem = s.mem := by
    refine ⟨_,thenDo 5 (exec_copy cur (by omega)) <|
      thenDo 4 (exec_word (by omega : k*n < 2^w)) <|
      thenDo 3 (exec_word (by omega : table m < 2^w)) <|
      thenDo 2 (exec_wordAdd (u := q) (v := 1) (by exact num) (by exact one) (by omega)) <|
      thenDo 1 (exec_word dim) (exec_toField (i := n) rfl dim),
      ⟨one,rfl⟩,rfl,cur,rfl,rfl,rfl,num,rfl⟩
  obtain ⟨d,init,h,out,ptr,len,src,size,tests,mem⟩ := prep
  obtain ⟨t,go,_,data,_,fr⟩ := histogram_spec (row := flat f) h out ptr len src room
    (by omega) (by omega) (.inl safe) (fun i => (congrFun mem _).trans (labels i))
  rw [show 4*(q+1)+k*n*10+13 = 6+(4*(q+1)+k*n*10+7) by omega]
  exact ⟨_,init.seq go,fun i => data i.castSucc,(fr.reg 1 (by decide)).trans h.one,
    (fr.reg 17 (by decide)).trans tests,(fr.reg 4 (by decide)).trans out,
    (fr.reg 12 (by decide)).trans size,fun j hj => (fr.mem j (by simp; omega)).trans (congrFun mem j)⟩

def scoreStart (p : ℕ) : Block :=
  .seq (.op (.copy 5 4)) <| .seq (.op (.const 4 (.word p))) (.op (.copy 2 17))

def opening (n m k v b : ℕ) : Block :=
  .seq (boundary m v b) <| .seq (countLabels n m k) <| .seq (scoreStart (b+m)) minimum

def openingTime (n m k q z : ℕ) := 4*m+30*q+13*z+10*(k*n)+45

variable {a : Input} {u : Vec a.m}
local notation "Z" => List.length (pairs a)
local notation "R" => b+(a.m+a.q)

def expansions (a : Input) (u : Vec a.m) :=
  scores a.n (fun i => sums a u (finSumFinEquiv (.inr i))) (sizes a.labels)

theorem opening_spec (h : Packed w a s) (data : Holds s v u)
    (safe : start a.n a.m a.k+1+Z+1+Z ≤ b) (endAt : R+(a.q+1) ≤ v)
    (top : v+a.m < 2^w)
    (dim : a.n < 2^w) (room : R+(a.q+1) < 2^w)
    (pos : ∀ i, 0 < balances a.n (sizes a.labels) i) (ne : 0 < a.q) :
    ∃ t, Exec w (opening a.n a.m a.k v b) s t (openingTime a.n a.m a.k a.q Z) ∧
      t.regs 8 = .inl (Order.firstMin (expansions a u) ne).val ∧
      t.regs 11 = .inr (expansions a u (Order.firstMin (expansions a u) ne)) ∧
      ∀ j, j < b ∨ R+(a.q+1) ≤ j → t.mem j = s.mem j := by
  obtain ⟨d,run,cap,cur,one,num,_,keep⟩ := boundary_spec h data safe (by omega) top
    (by omega : R < 2^w)
  have labels : Indices d (table a.m) (flat a.labels) := by
    intro i
    unfold start at safe
    exact (keep _ (by omega)).trans (h.table.labels i)
  obtain ⟨e,count,cells,inc,tests,out,size,rest⟩ := countLabels_spec one num cur labels
    dim (by omega) room
  have prep : ∃ f, Exec w (scoreStart (b+a.m)) e f 3 ∧ Bounds f a.q ∧ f.regs 4 = .inl (b+a.m) ∧
      f.regs 5 = .inl R ∧ f.regs 12 = .inr (a.n:ℝ) ∧ f.mem = e.mem := by
    refine ⟨_,thenDo 2 (exec_copy out (by omega)) <|
      thenDo 1 (exec_word (by omega : b+a.m < 2^w))
        (exec_copy (n := a.q) (by exact tests) (by omega)),⟨inc,rfl⟩,rfl,rfl,size,rfl⟩
  obtain ⟨f,startup,head,l,r,len,mem⟩ := prep
  have vals : Holds f (b+a.m) (fun i : Fin a.q => sums a u (finSumFinEquiv (.inr i))) := by
    intro i
    rw [mem,rest _ (by omega),Nat.add_assoc]
    exact cap (finSumFinEquiv (.inr i))
  obtain ⟨t,finish,idx,val,fr⟩ := minimum_spec head l r len (by omega : b+a.m+a.q < 2^w)
    (by omega) (by omega) vals (fun i => (congrFun mem _).trans (cells i)) pos ne
  have clock : openingTime a.n a.m a.k a.q Z = 4*(a.m+a.q)+Z*13+17+
      (4*(a.q+1)+a.k*a.n*10+13+(3+(22*a.q+8))) := by unfold openingTime; omega
  rw [clock]
  refine ⟨_,run.seq (count.seq (startup.seq finish)),idx,val,?_⟩
  intro j hj
  rw [fr _ (by omega),mem,rest _ (by omega),keep _ (by omega)]

end UniformCut.SparseTests.Owners

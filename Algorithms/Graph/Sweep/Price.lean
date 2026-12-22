import Algorithms.Graph.Sweep.Prefix

namespace GraphAlgorithms.Sweep
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
variable {n m w i j k p : ℕ} {G : Graph n m} {x : Vec n} {π : Order n} {s d t : D}

/-- At iteration k+1, the inclusive prefix sum in slot k is the capacity.
The only divisions are for prefixes of size strictly between 0 and n. -/
def quotePrice : Block :=
  .seq (.op (.alu .wordSub 10 ![3,1])) <| .seq (loadAt 8 8 4 10) <|
  .seq (.op (.alu .toField 9 ![3])) <| .seq (.op (.alu .wordSub 11 ![14,3])) <|
  .seq (.op (.alu .toField 11 ![11])) <| .seq (takeMin 9 11) (.op (.alu .div 8 ![8,9]))

theorem quote_spec (space : Space w n m) (h : Args n m s) (data : Costs G x π s)
    (idx : s.regs 3 = .inl (k+1)) (hk : k+1 < n) :
    ∃ d, Exec w quotePrice s d 9 ∧ d.regs 8 = .inr (price G π (k+1)) ∧
      d.regs 10 = .inl k ∧ d.regs 3 = .inl (k+1) ∧ Keep s d ∧ d.mem = s.mem := by
  have off := positions (n := n) (m := m)
  have room := space.2
  have fit : n < 2^w := by omega
  let c := Cut.capacity G (pref π (k+1))
  let u := s.set 10 (.inl k)
  have dec := exec_wordSub (dst := 10) idx h.one (hk.trans fit) (by omega)
  have read := exec_loadFieldAt (s := u) (base := 4) (index := 10) (dst := 8) (tmp := 8)
    h.dest rfl (by omega : costs n m+k < 2^w) (data.cost k (by omega))
  let y := (u.set 8 (.inl (costs n m+k))).set 8 (.inr c)
  have cast := exec_toField (s := y) (dst := 9) (a := 3) idx (hk.trans fit)
  let z := y.set 9 (.inr (↑(k+1 : ℕ)))
  have sub := exec_wordSub (s := z) (dst := 11) (a := 14) (b := 3) h.rows idx fit hk.le
  let l := z.set 11 (.inl (n-(k+1)))
  have other := exec_toField (s := l) (dst := 11) (a := 11) rfl (by omega : n-(k+1) < 2^w)
  let v := l.set 11 (.inr (↑(n-(k+1) : ℕ)))
  obtain ⟨d,both,val,keep⟩ := takeMin_spec (s := v) (a := 9) (b := 11)
    (x := ↑(k+1 : ℕ)) (y := ↑(n-(k+1) : ℕ)) w rfl rfl
  have den : d.regs 9 = .inr (Cut.balance (pref π (k+1)) : ℝ) := by
    rw [Cut.balance,card_pref π hk.le,Nat.cast_min]
    exact val
  have pos : 0 < Cut.balance (pref π (k+1)) :=
    (Cut.balance_pos _).mpr (by rw [Cut.Valid,card_pref π hk.le]; omega)
  have cap : d.regs 8 = .inr c := (keep.reg 8 (by decide)).trans rfl
  have div := exec_div (w := w) (dst := 8) cap den (by exact_mod_cast pos.ne')
  refine ⟨_,dec.seq (read.seq (cast.seq (sub.seq (other.seq (both.seq div))))),rfl,
    (keep.reg 10 (by decide)).trans rfl,(keep.reg 3 (by decide)).trans idx,?_,keep.mem_eq⟩
  intro i hi
  obtain ⟨_,a,b,f,g⟩ := protected_ne hi
  exact (Function.update_of_ne a _ _).trans ((keep.reg i b).trans
    (by simp [v,l,z,y,u,Data.set,a,b,f,g]))

def adjacent : Block :=
  .seq (loadAt 9 9 15 10) <| .seq (loadAt 9 9 16 9) <|
  .seq (loadAt 11 11 15 3) (loadAt 11 11 16 11)

def gapTest : Cond real 24 := .test .lt ![9,11]

theorem adjacent_spec (space : Space w n m) (h : Args n m s) (table : Table G x π s)
    (prev : s.regs 10 = .inl k) (idx : s.regs 3 = .inl (k+1)) (hk : k+1 < n) :
    ∃ d, Exec w adjacent s d 8 ∧
      gapTest.eval w d = some (decide (x (π ⟨k,by omega⟩) < x (π ⟨k+1,hk⟩))) ∧
      d.regs 8 = s.regs 8 ∧ d.regs 3 = .inl (k+1) ∧ Keep s d ∧ d.mem = s.mem := by
  have off := positions (n := n) (m := m)
  have room := space.2
  let a : Fin n := ⟨k,by omega⟩
  let b : Fin n := ⟨k+1,hk⟩
  have val := keys table.input
  unfold adjacent
  refine ⟨_,thenDo 6 (exec_loadWordAt h.order prev (by omega : vertices n m+k < 2^w)
    (by omega : (π a).val < 2^w) (table.order.vertex a)) <|
    thenDo 4 (exec_loadFieldAt (by exact h.key) rfl (by omega : scores m+(π a).val < 2^w)
      (x := x (π a)) (by exact val _)) <|
    thenDo 2 (exec_loadWordAt (by exact h.order) (by exact idx)
      (by omega : vertices n m+(k+1) < 2^w) (by omega : (π b).val < 2^w)
      (by exact table.order.vertex b))
    (exec_loadFieldAt (by exact h.key) rfl (by omega : scores m+(π b).val < 2^w)
      (x := x (π b)) (by exact val _)),lt_eval (K := ℝ) (a := 9) (b := 11) w rfl rfl,rfl,idx,?_,rfl⟩
  intro i hi
  obtain ⟨_,_,p,_,q⟩ := protected_ne hi
  simp [Data.set,p,q]


end
end GraphAlgorithms.Sweep

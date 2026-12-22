import Algorithms.Graph.Sweep.Edges

namespace GraphAlgorithms.Sweep
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
variable {n m w i j k p : ℕ} {G : Graph n m} {x : Vec n} {π : Order n} {s d t : D}

/-- Replace the difference array by inclusive prefix sums in place. -/
def addNext : Block :=
  .seq (loadAt 9 10 4 3) <| .seq (.op (.alu .add 8 ![8,9])) <|
  .seq (storeAt 8 10 4 3) (.op (.alu .wordAdd 3 ![3,1]))

def fill : Block :=
  .seq (.seq (.op (.copy 3 0)) (.op (.const 8 (.rational 0)))) (.loop (belowLength 3 14) addNext)

structure Filling (G : Graph n m) (π : Order n) (s : D) (i : ℕ) (d : D) : Prop
    extends Args n m d where
  idx : d.regs 3 = .inl i
  acc : d.regs 8 = .inr (Cut.capacity G (pref π i))
  done : ∀ j, j < i → d.mem (costs n m+j) = .inr (Cut.capacity G (pref π (j+1)))
  rest : Outside s d (costs n m) i

theorem fill_spec (space : Space w n m) (h : Args n m s) (data : Holds s (costs n m) (diff G π)) :
    ∃ t, Exec w fill s t (8*n+4) ∧ Filling G π s n t := by
  have off := positions (n := n) (m := m)
  have room := space.2
  have fit : n < 2^w := by omega
  let u := (s.set 3 (.inl 0)).set 8 (.inr 0)
  have init := (exec_copy (dst := 3) h.zero (Nat.two_pow_pos w)).seq (exec_zero (dst := 8))
  have start : Filling G π s 0 u := by
    refine ⟨h.keep ?_,rfl,?_,by simp,fun _ _ => rfl⟩
    · intro j hj _
      obtain ⟨a,b,_⟩ := protected_ne hj
      simp [u,Data.set,a,b]
    · simp [u,Data.set,Cut.capacity]
  have step (i d) (g : Filling G π s i d) (lt : i < n) :
      ∃ e, Exec w addNext d e 6 ∧ Filling G π s (i+1) e := by
    let a := costs n m+i
    let j : Fin n := ⟨i,lt⟩
    have ha : costs n m+i < 2^w := by omega
    have read := exec_loadFieldAt (dst := 9) (tmp := 10) g.dest g.idx ha
      ((g.rest _ (by omega)).trans (data j))
    let v := (d.set 10 (.inl a)).set 9 (.inr (diff G π j))
    have add := exec_add (s := v) (dst := 8) (a := 8) (b := 9) (w := w)
      (x := Cut.capacity G (pref π i)) (y := diff G π j) g.acc rfl
    rw [← capacity_step G π j] at add
    let y := v.set 8 (.inr (Cut.capacity G (pref π (i+1))))
    have put := exec_storeFieldAt (s := y) (base := 4) (index := 3) (src := 8) (tmp := 10)
      g.dest g.idx ha (by decide) (x := Cut.capacity G (pref π (i+1))) rfl
    let z := (y.set 10 (.inl a)).write a (.inr (Cut.capacity G (pref π (i+1))))
    have inc := exec_wordAdd (x := z) (a := 3) (b := 1) (dst := 3)
      g.idx g.one (by omega : i+1 < 2^w)
    refine ⟨_,read.seq (add.seq (put.seq inc)),g.toArgs.keep ?_,rfl,rfl,?_,?_⟩
    · intro l hl _
      obtain ⟨a',b,c,f,_⟩ := protected_ne hl
      simp [z,y,v,Data.write,Data.set,a',b,c,f]
    · intro l hl
      by_cases same : l = i
      · subst l; simp [z,Data.set,Data.write,a]
      exact (Function.update_of_ne (show costs n m+l ≠ a by unfold a; omega) _ _).trans
        (g.done l (by omega))
    · intro l hl
      exact (Function.update_of_ne (show l ≠ a by unfold a; omega) _ _).trans (g.rest l (by omega))
  obtain ⟨t,run,ans⟩ := scanExact 3 14 fit (Filling G π s) (fun _ _ g => ⟨g.idx,g.rows⟩)
    start step
  rw [show 8*n+4 = 2+(n*(6+2)+2) by omega]
  exact ⟨_,init.seq run,ans⟩

structure Costs (G : Graph n m) (x : Vec n) (π : Order n) (s : D) : Prop extends Table G x π s where
  cost : ∀ j, j < n → s.mem (costs n m+j) = .inr (Cut.capacity G (pref π (j+1)))

theorem Costs.keep (h : Costs G x π s) (same : d.mem = s.mem) : Costs G x π d :=
  ⟨h.toTable.keep (fun _ _ => congrFun same _),fun j hj => (congrFun same _).trans (h.cost j hj)⟩


end
end GraphAlgorithms.Sweep

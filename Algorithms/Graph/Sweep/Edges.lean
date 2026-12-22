import Algorithms.Graph.Sweep.Input

namespace GraphAlgorithms.Sweep
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
variable {n m w i j k p : ℕ} {G : Graph n m} {x : Vec n} {π : Order n} {s d t : D}

/-- Read a triple and replace both endpoints by their ranks. -/
def endpoints : Block :=
  .seq (.op (.alu .wordMul 10 ![3,6])) <| .seq (loadAt 9 9 1 10) <|
  .seq (loadAt 9 9 5 9) <| .seq (loadAt 11 11 7 10) <|
  .seq (loadAt 11 11 5 11) (loadAt 8 8 6 10)

theorem endpoints_spec (space : Space w n m) (h : Args n m s) (table : Table G x π s)
    (e : Fin m) (idx : s.regs 3 = .inl e.val) :
    ∃ d, Exec w endpoints s d 11 ∧ d.regs 9 = .inl (π.symm (G.src e)).val ∧
      d.regs 11 = .inl (π.symm (G.dst e)).val ∧ d.regs 8 = .inr (G.weight e) ∧
      d.regs 3 = .inl e.val ∧ Keep s d ∧ d.mem = s.mem := by
  have off := positions (n := n) (m := m)
  have room := space.2
  have x0 : s.mem (1+e.val*3) = .inl (G.src e).val := by
    rw [Nat.add_comm]; exact Scan.cell table.input ((request G x).field e 0 (by decide))
  have x1 : s.mem (2+e.val*3) = .inl (G.dst e).val := by
    rw [Nat.add_comm]; exact Scan.cell table.input ((request G x).field e 1 (by decide))
  have x2 : s.mem (3+e.val*3) = .inr (G.weight e) := by
    rw [Nat.add_comm]; exact Scan.cell table.input ((request G x).field e 2 (by decide))
  have key (j : Fin n) : s.mem (ranks n m+j.val) = .inl (π.symm j).val := table.order.rank j
  unfold endpoints
  refine ⟨_,thenDo 10 (exec_wordMul idx h.three (by omega) (by omega) (by omega)) <|
    thenDo 8 (exec_loadWordAt (by exact h.one) rfl (by omega : 1+e.val*3 < 2^w)
      (by omega : (G.src e).val < 2^w) (by exact x0)) <|
    thenDo 6 (exec_loadWordAt (by exact h.rank) rfl (by omega : ranks n m+(G.src e).val < 2^w)
      (by omega : (π.symm (G.src e)).val < 2^w) (by exact key _)) <|
    thenDo 4 (exec_loadWordAt (by exact h.two) rfl (by omega : 2+e.val*3 < 2^w)
      (by omega : (G.dst e).val < 2^w) (by exact x1)) <|
    thenDo 2 (exec_loadWordAt (by exact h.rank) rfl (by omega : ranks n m+(G.dst e).val < 2^w)
      (by omega : (π.symm (G.dst e)).val < 2^w) (by exact key _))
    (exec_loadFieldAt (by exact h.three) rfl (by omega : 3+e.val*3 < 2^w)
      (x := G.weight e) (by exact x2)),rfl,rfl,rfl,idx,?_,rfl⟩
  intro j hj
  obtain ⟨_,a,b,c,f⟩ := protected_ne hj
  simp [Data.set,a,b,c,f]

def pickRank (upper : Bool) : Block :=
  .branch (if upper then belowLength 9 11 else belowLength 11 9) (.op (.copy 9 11)) .skip

theorem pick_spec (upper : Bool) (a b : Fin n) (l : s.regs 9 = .inl a.val)
    (r : s.regs 11 = .inl b.val) (fit : n < 2^w) :
    ∃ d, Exec w (pickRank upper) s d 2 ∧
      d.regs 9 = .inl (if upper then max a b else min a b).val ∧ Frame {9} ∅ s d := by
  let P := if upper then a.val < b.val else b.val < a.val
  have test : ((if upper then belowLength 9 11 else belowLength 11 9) : Cond real 24).eval w s =
      some (decide P) := by
    cases upper
    · exact wordLt_eval (b.isLt.trans fit) (a.isLt.trans fit) r l
    · exact wordLt_eval (a.isLt.trans fit) (b.isLt.trans fit) l r
  have val : (if upper then max a b else min a b).val = if P then b.val else a.val := by
    cases upper <;> simp [P] <;> split <;> omega
  rw [val]
  by_cases yes : P
  · rw [ite_eq_left yes]
    exact ⟨_,.branch_pos (test.trans (by simp [yes])) (exec_copy r (b.isLt.trans fit)),rfl,
      Frame.set ..⟩
  rw [ite_eq_right yes]
  exact ⟨s,.branch_neg (test.trans (by simp [yes])) .skip,l,Frame.refl _⟩



def contribution (upper : Bool) : Block :=
  .seq endpoints <| .seq (pickRank upper) (if upper then .op (.alu .neg 8 ![8]) else .skip)

theorem accumulate (upper : Bool) (space : Space w n m) (h : Args n m s)
    (table : Table G x π s) (v : Vec n) (init : Holds s (costs n m) v) :
    ∃ d, Exec w (scatter (contribution upper)) s d (1+(m*((if upper then 14 else 13)+7)+2)) ∧
      Writes w (scatter (contribution upper)) s (costs n m) n ∧
      Holds d (costs n m) (v + if upper then Graph.gather (hi G π) (-G.weight)
        else Graph.gather (lo G π) G.weight) ∧ Keep s d ∧ Outside s d (costs n m) n := by
  have off := positions (n := n) (m := m)
  have room := space.2
  let key := if upper then hi G π else lo G π
  let wt := if upper then -G.weight else G.weight
  rw [show v + (if upper then Graph.gather (hi G π) (-G.weight) else Graph.gather (lo G π) G.weight)
      = scattered key wt v by cases upper <;> rfl]
  apply scatter_spec key wt v h.toBounds h.dest (by omega) (by omega) init
    (by cases upper <;> rfl)
  intro e d keep rest idx
  have args := h.keep (d := d) (fun i hi _ => keep i hi)
  obtain ⟨u,read,l,r,val,cnt,k,mem⟩ := endpoints_spec space args (table.keep rest) e idx
  obtain ⟨y,cmp,win,frame⟩ := pick_spec upper _ _ l r (by omega : n < 2^w)
  have saved : Keep d y :=
    fun j hj => (frame.reg j (protected_ne hj).2.2.1).trans (k j hj)
  have value := (frame.reg 8 (by decide)).trans val
  have index := (frame.reg 3 (by decide)).trans cnt
  cases upper
  · exact ⟨y,read.seq (cmp.seq .skip),win,value,index,saved,frame.mem_eq.trans mem⟩
  · have neg := exec_neg (w := w) (dst := 8) value
    exact ⟨_,read.seq (cmp.seq neg),win,rfl,index,
      fun j hj => (Function.update_of_ne (protected_ne hj).2.1 _ _).trans (saved j hj),
      frame.mem_eq.trans mem⟩

def difference : Block :=
  .seq (zeroScatter (contribution false)) (scatter (contribution true))

theorem difference_spec (space : Space w n m) (h : Args n m s) (ptr : s.regs 13 = .inl (costs n m))
    (table : Table G x π s) :
    ∃ t, Exec w difference s t (4*n+41*m+10) ∧ Args n m t ∧
      Holds t (costs n m) (diff G π) ∧ Outside s t (costs n m) n := by
  have off := positions (n := n) (m := m)
  have room := space.2
  obtain ⟨d,run,_,data,_,frame⟩ := zeroScatter_spec (w := w) (element := contribution false) (b := m*20)
    (result := Graph.gather (lo G π) G.weight) ptr h.rows h.one (by omega) (by
      intro u regs rest zero
      have head := h.keep (d := u) (by
        intro i hi ne
        obtain ⟨_,a,_,_,b⟩ := protected_ne hi
        exact regs _ (by simp [a,b,ne]))
      simpa only [Bool.false_eq_true,↓reduceIte,zero_add] using
        accumulate false space head (table.keep rest) 0 zero)
  have hd := h.keep (d := d) (by
    intro i hi ne
    obtain ⟨a,b,c,f,g⟩ := protected_ne hi
    exact frame.reg _ (by simp [a,b,c,f,g,ne]))
  have rest : Outside s d (costs n m) n := fun j hj =>
    frame.mem j (by simp only [Set.mem_Ico]; omega)
  obtain ⟨t,next,_,ans,save,out⟩ := accumulate true space hd (table.keep rest) _ data
  rw [show 4*n+41*m+10 = (4*n+m*20+7)+(1+(m*21+2)) by omega]
  exact ⟨_,run.seq next,hd.keep (fun i hi _ => save i hi),ans,
    fun j hj => (out j hj).trans (rest j hj)⟩

end
end GraphAlgorithms.Sweep

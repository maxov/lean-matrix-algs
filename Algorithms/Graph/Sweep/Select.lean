import Algorithms.Graph.Sweep.Price

namespace GraphAlgorithms.Sweep
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
variable {n m w i j k p : ℕ} {G : Graph n m} {x : Vec n} {π : Order n} {s d t : D}

structure BestSoFar (G : Graph n m) (x : Vec n) (π : Order n) (k : ℕ) (s : D) : Prop
    extends Args n m s where
  data : Costs G x π s
  best : ∃ p, Leader G x π k p ∧ s.regs 17 = .inl p ∧ s.regs 18 = .inr (price G π p)

theorem BestSoFar.keep (h : BestSoFar G x π k s) (save : Keep s d) (mem : d.mem = s.mem) :
    BestSoFar G x π k d := by
  obtain ⟨p,l,idx,val⟩ := h.best
  exact ⟨h.toArgs.keep (fun i hi _ => save i hi),h.data.keep mem,p,l,
    (save 17 (by decide)).trans idx,(save 18 (by decide)).trans val⟩

def save : Block := .seq (.op (.copy 17 3)) (.op (.copy 18 8))

def consider : Block := .branch gapTest
  (.branch (belowLength 17 1) save (.branch (.test .lt ![8,18]) save .skip)) .skip

theorem consider_spec (space : Space w n m) (h : BestSoFar G x π k s)
    (idx : s.regs 3 = .inl (k+1)) (hk : k+1 < n) (val : s.regs 8 = .inr (price G π (k+1)))
    (test : gapTest.eval w s = some (decide (x (π ⟨k,by omega⟩) < x (π ⟨k+1,hk⟩)))) :
    ∃ d, ExecWithin w consider s d 6 ∧ BestSoFar G x π (k+1) d ∧ d.regs 3 = .inl (k+1) ∧
      d.mem = s.mem := by
  have off := positions (n := n) (m := m)
  have room := space.2
  obtain ⟨p,best,cur,old⟩ := h.best
  by_cases gap : Gap x π (k+1)
  case neg =>
    have no := mt (gap_iff k hk).mpr gap
    exact ⟨s,⟨2,by decide,.branch_neg (test.trans (by simp [no])) .skip⟩,
      ⟨h.toArgs,h.data,p,best.miss gap,cur,old⟩,idx,rfl⟩
  have yes := test.trans (show some (decide (x (π ⟨k,by omega⟩) < x (π ⟨k+1,hk⟩))) = some true
    by simp [(gap_iff k hk).mp gap])
  have hp : p < n := by
    by_cases eq : p = 0
    · omega
    exact (best.valid eq).bounds.2
  have empty := wordLt_eval (by omega : p < 2^w) (by omega : 1 < 2^w) cur h.one
  let u := s.set 17 (.inl (k+1))
  let v := u.set 18 (.inr (price G π (k+1)))
  have put : Exec w save s v 2 := by
    refine (exec_copy (dst := 17) idx (by omega : k+1 < 2^w)).seq (.op ?_)
    change (Op.copy (M := real) 18 8).eval w u = some v
    simp [Op.eval,Data.move,u,v,Data.set,real,model,admissible,val]
  have take (b : Leader G x π (k+1) (k+1)) : BestSoFar G x π (k+1) v :=
    ⟨⟨⟨h.one,h.len⟩,h.zero,h.dest,h.rank,h.three,h.two,h.rows,h.order,h.key⟩,
      h.data.keep rfl,k+1,b,rfl,rfl⟩
  by_cases zero : p = 0
  · exact ⟨v,⟨4,by decide,.branch_pos yes (.branch_pos (empty.trans (by simp [zero])) put)⟩,
      take (best.take gap (.inl zero)),idx,rfl⟩
  have someBest := empty.trans (show some (decide (p < 1)) = some false by simp [zero])
  have cmp := lt_eval (K := ℝ) w val old
  by_cases improve : price G π (k+1) < price G π p
  · exact ⟨v,⟨6,le_rfl,.branch_pos yes (.branch_neg someBest
      (.branch_pos (cmp.trans (by simp [improve])) put))⟩,
      take (best.take gap (.inr improve)),idx,rfl⟩
  exact ⟨s,⟨5,by decide,.branch_pos yes (.branch_neg someBest
      (.branch_neg (cmp.trans (by simp [improve])) .skip))⟩,
    ⟨h.toArgs,h.data,p,best.stay zero (le_of_not_gt improve),cur,old⟩,idx,rfl⟩

def visit : Block := .seq quotePrice <| .seq adjacent <|
  .seq consider (.op (.alu .wordAdd 3 ![3,1]))

def selectGap : Block :=
  .seq (.op (.copy 3 1)) <| .seq (.op (.copy 17 0)) <|
  .seq (.op (.const 18 (.rational 0))) (.loop (belowLength 3 14) visit)

theorem select_spec (space : Space w n m) (h : Args n m s) (data : Costs G x π s) (pos : 0 < n) :
    ∃ t, ExecWithin w selectGap s t (26*n+5) ∧ BestSoFar G x π (n-1) t ∧ t.mem = s.mem := by
  have off := positions (n := n) (m := m)
  have room := space.2
  have fit : n < 2^w := by omega
  let I (i : ℕ) (d : D) := 0 < i ∧ d.regs 3 = .inl i ∧ BestSoFar G x π (i-1) d ∧ d.mem = s.mem
  have step (i d) (hd : I i d) (lt : i < n) : ∃ e, ExecWithin w visit d e 24 ∧ I (i+1) e := by
    obtain ⟨positive,idx,best,mem⟩ := hd
    obtain _|k := i
    · omega
    obtain ⟨u,priceRun,value,prev,cur,keep,eq⟩ := quote_spec space best.toArgs best.data idx lt
    have bu := best.keep keep eq
    obtain ⟨v,lookup,test,price',cur',saved,same⟩ := adjacent_spec space bu.toArgs
      bu.data.toTable prev cur lt
    obtain ⟨y,run,leader,here,rest⟩ := consider_spec space (bu.keep saved same) cur' lt
      (price'.trans value) test
    have inc := exec_wordAdd (dst := 3) here leader.one (by omega : k+1+1 < 2^w)
    refine ⟨_,priceRun.within.seq (lookup.within.seq (run.seq inc.within)),by omega,rfl,
      leader.keep ?_ rfl,rest.trans (same.trans (eq.trans mem))⟩
    exact fun j hj => Function.update_of_ne hj.1 _ _
  let u := ((s.set 3 (.inl 1)).set 17 (.inl 0)).set 18 (.inr 0)
  have start : I 1 u := by
    refine ⟨by decide,rfl,
      ⟨⟨⟨h.one,h.len⟩,h.zero,h.dest,h.rank,h.three,h.two,h.rows,h.order,h.key⟩,
       data.keep rfl,0,⟨by simp,?_⟩,rfl,?_⟩,rfl⟩
    · intro j hj gap
      have := gap.bounds
      omega
    · simp [u,Data.set,price,Cut.expansion,Cut.capacity]
  obtain ⟨d,run,_,_,best,mem⟩ := scanFrom 3 14 fit (show 1 ≤ n from pos) I
    (fun _ _ a => ⟨a.2.1,a.2.2.1.rows⟩) start step
  have idx := exec_copy (dst := 3) h.one (by omega : 1 < 2^w)
  have zero := exec_copy (s := s.set 3 (.inl 1)) (dst := 17) (a := 0) (n := 0)
    h.zero (Nat.two_pow_pos w)
  exact ⟨d,(idx.within.seq (zero.within.seq ((exec_zero (dst := 18)).within.seq run))).mono
    (by omega),best,mem⟩


end
end GraphAlgorithms.Sweep

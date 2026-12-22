import Algorithms.Graph.Sweep.FirstGap
import Algorithms.Machine.Memory.Scratch

namespace GraphAlgorithms.Sweep
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
variable {n m w i j k p : ℕ} {G : Graph n m} {x : Vec n} {π : Order n} {s d t : D} {A : ℝ}

def tryGap : Block := .seq quotePrice <| .seq adjacent <|
  .seq testGap (.op (.alu .wordAdd 3 ![3,1]))

def firstGap : Block :=
  .seq (loadAt 18 18 16 14) <| .seq (.op (.copy 3 1)) <| .seq (.op (.copy 17 0))
    (.loop (belowLength 3 14) tryGap)

theorem firstGap_spec (space : Space w n m) (h : Args n m s) (data : Costs G x π s)
    (pos : 0 < n) (bound : s.mem (out n m) = .inr A) :
    ∃ t, ExecWithin w firstGap s t (28*n+6) ∧ Args n m t ∧ t.mem = s.mem ∧
      ∃ p, First G x π A (n-1) p ∧ t.regs 17 = .inl p := by
  have off := positions (n := n) (m := m)
  have room := space.2
  have fit : n < 2^w := by omega
  let I (i : ℕ) (d : D) := 0 < i ∧ d.regs 3 = .inl i ∧ Args n m d ∧ d.mem = s.mem ∧
    d.regs 18 = .inr A ∧ ∃ p, First G x π A (i-1) p ∧ d.regs 17 = .inl p
  have step (i d) (hd : I i d) (lt : i < n) : ∃ e, ExecWithin w tryGap d e 26 ∧ I (i+1) e := by
    obtain ⟨positive,idx,hd,mem,limit,p,best,win⟩ := hd
    obtain _|k := i
    · omega
    obtain ⟨u,priceRun,value,prev,cur,keep,eq⟩ := quote_spec space hd (data.keep mem) idx lt
    have hu := hd.keep (fun j hj _ => keep j hj)
    obtain ⟨v,lookup,test,price',cur',saved,same⟩ := adjacent_spec space hu
      (data.keep (eq.trans mem)).toTable prev cur lt
    have kv := keep.trans saved
    have hv := hd.keep (fun j hj _ => kv j hj)
    have va := (kv 18 (by decide)).trans limit
    obtain ⟨y,run,q,leader,here⟩ := testGap_spec space best hv.one hv.rows cur' lt
      (price'.trans value) ((kv 17 (by decide)).trans win) va test
    have fr := Frame.scratch run {10,17} (by decide)
    have hy : Args n m y :=
      ⟨⟨(fr.reg 1 (by decide)).trans hv.one,(fr.reg 2 (by decide)).trans hv.len⟩,
       (fr.reg 0 (by decide)).trans hv.zero,(fr.reg 4 (by decide)).trans hv.dest,
       (fr.reg 5 (by decide)).trans hv.rank,(fr.reg 6 (by decide)).trans hv.three,
       (fr.reg 7 (by decide)).trans hv.two,(fr.reg 14 (by decide)).trans hv.rows,
       (fr.reg 15 (by decide)).trans hv.order,(fr.reg 16 (by decide)).trans hv.key⟩
    have inc := exec_wordAdd (dst := 3) ((fr.reg 3 (by decide)).trans cur') hy.one
      (by omega : k+1+1 < 2^w)
    exact ⟨_,priceRun.within.seq (lookup.within.seq (run.seq inc.within)),by omega,rfl,
      hy.keep (fun _ hj _ => Function.update_of_ne hj.1 _ _),
      fr.mem_eq.trans (same.trans (eq.trans mem)),(fr.reg 18 (by decide)).trans va,q,leader,here⟩
  let d := s.set 18 (.inl (out n m))
  let u := ((d.set 18 (.inr A)).set 3 (.inl 1)).set 17 (.inl 0)
  have start : I 1 u := by
    refine ⟨by decide,rfl,⟨⟨h.one,h.len⟩,h.zero,h.dest,h.rank,h.three,h.two,h.rows,h.order,h.key⟩,
      rfl,rfl,0,⟨le_rfl,by simp,?_⟩,rfl⟩
    intro j hj e
    have := e.1.bounds
    omega
  obtain ⟨y,run,_,_,hy,mem,_,endState⟩ := scanFrom 3 14 fit (show 1 ≤ n from pos) I
    (fun _ _ a => ⟨a.2.1,a.2.2.1.rows⟩) start step
  have read := exec_loadFieldAt (dst := 18) (tmp := 18) h.key h.rows
    (by omega : scores m+n < 2^w) bound
  have idx := exec_copy (s := d.set 18 (.inr A)) (a := 1) (dst := 3) (n := 1)
    h.one (by omega : 1 < 2^w)
  have zero := exec_copy (s := (d.set 18 (.inr A)).set 3 (.inl 1)) (dst := 17) (a := 0)
    (n := 0) h.zero (Nat.two_pow_pos w)
  exact ⟨_,(read.within.seq (idx.within.seq (zero.within.seq run))).mono (by omega),hy,mem,endState⟩

end
end GraphAlgorithms.Sweep

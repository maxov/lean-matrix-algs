import Algorithms.Graph.Sweep.Side

namespace GraphAlgorithms.Sweep
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
variable {n m w i j k p : ℕ} {G : Graph n m} {x : Vec n} {π : Order n} {s d t : D}

structure Result (G : Graph n m) (x : Vec n) (d : D) : Prop extends Bounds d n where
  base : d.regs 4 = .inl (vertices n m)
  key : d.regs 16 = .inl (scores m)
  ptr : d.regs 19 = .inl (out n m)
  head : d.mem (out n m) = .inl n
  input : OutputsSlice d.mem 0 (request G x).cells
  chosen : ∃ S, Optimal G x S ∧ Holds d (vertices n m) (Cut.indicator S)

def prefixCosts : Block := .seq point (.seq difference fill)

theorem prefixCosts_spec (space : Space w n m)
    (h : Tournament.Header w n (scores m) (vertices n m) s) (table : Table G x π s) :
    ∃ c, Exec w prefixCosts s c (12*n+41*m+22) ∧ Args n m c ∧
      Costs G x π c ∧ Outside s c (costs n m) n := by
  obtain ⟨a,init,g,ptr,eq⟩ := point_spec h table.input
  have ta : Table G x π a := table.keep (fun _ _ => congrFun eq _)
  obtain ⟨b,diff,gb,dx,rb⟩ := difference_spec space g ptr ta
  obtain ⟨c,pref,gc⟩ := fill_spec space gb dx
  have tc : Costs G x π c := ⟨(ta.keep rb).keep gc.rest,gc.done⟩
  rw [show 12*n+41*m+22 = 8+(4*n+41*m+10+(8*n+4)) by omega]
  exact ⟨_,init.seq (diff.seq pref),gc.toArgs,tc,
    fun j hj => (gc.rest j hj).trans ((rb j hj).trans (congrFun eq _))⟩

def sweep : Block :=
  .seq prefixCosts <| .seq selectGap <|
  .seq writeSide (storeAt 2 19 16 2)

theorem sweep_spec (sorted : Monotone (x ∘ π)) (nonconst : ∃ i j, x i < x j)
    (space : Space w n m) (h : Tournament.Header w n (scores m) (vertices n m) s)
    (table : Table G x π s) :
    ∃ t, ExecWithin w sweep s t (48*n+41*m+37) ∧ Result G x t ∧ Outside s t (out n m) (4*n+2) := by
  have off := positions (n := n) (m := m)
  have room := space.2
  have hn : 0 < n := by obtain ⟨i,_⟩ := nonconst; exact Nat.zero_lt_of_lt i.isLt
  have fit : n < 2^w := by omega
  obtain ⟨c,build,ptr,tc,low⟩ := prefixCosts_spec space h table
  obtain ⟨d,scan,gd,mem⟩ := select_spec space ptr tc hn
  obtain ⟨k,best,win,_⟩ := gd.best
  have opt := best.optimal sorted nonconst
  have lt : k < n := by
    by_cases zero : k = 0
    · omega
    exact (best.valid zero).bounds.2
  obtain ⟨e,write,ans,one,len,base,key,rest⟩ :=
    writeSide_spec space gd.toArgs gd.data.order win lt
  have put := exec_storeWordAt (tmp := 19) key len (by omega : scores m+n < 2^w)
    (by decide) len fit
  let t := (e.set 19 (.inl (out n m))).write (out n m) (.inl n)
  have frame : Outside s t (out n m) (4*n+2) := by
    intro j hj
    exact (Function.update_of_ne (show j ≠ out n m by omega) _ _).trans
      ((rest _ (by omega)).trans ((congrFun mem _).trans (low _ (by omega))))
  refine ⟨t,(build.within.seq (scan.seq (write.seq put.within))).mono (by omega),⟨⟨one,len⟩,base,key,rfl,
    by simp [t,Data.write],?_,_,opt,?_⟩,frame⟩
  · apply keepSlice table.input
    intro j hj
    rw [EnergyInput.size] at hj
    change j < m*3+1+(n+1) at hj
    exact frame _ (by omega)
  · intro j
    exact (Function.update_of_ne (show vertices n m+j.val ≠ out n m by omega) _ _).trans (ans j)

def beginScan : Block := .seq (.op (.const 0 (.word 0))) setup

def scan : Block := .seq beginScan (.seq Tournament.setup sweep)
def program : Block := .seq beginScan (.seq Tournament.sort sweep)
def scanTime (n m : ℕ) := 48*n+41*m+52
def time (n m : ℕ) := 107*n+41*m+19*(n*Nat.log 2 n)+60

theorem begin_spec (cells : OutputsSlice s.mem 0 (request G x).cells) (space : Space w n m) :
    ∃ d, Exec w beginScan s d 10 ∧ Tournament.Input w n (scores m) (vertices n m) d ∧
      d.mem = s.mem := by
  have zero := exec_word (s := s) (dst := 0) (Nat.two_pow_pos w)
  obtain ⟨d,run,h,mem⟩ := setup_spec (s := s.set 0 (.inl 0)) (G := G) (x := x) rfl cells space
  exact ⟨_,zero.seq run,h,mem⟩

private theorem finish {code : Block} {b : ℕ} (space : Space w n m)
    (sorted : Monotone (x ∘ π)) (nonconst : ∃ i j, x i < x j)
    (cells : OutputsSlice s.mem 0 (request G x).cells) (init : Exec w beginScan s d 10)
    (mem : d.mem = s.mem) (run : ExecWithin w code d t b)
    (h : Tournament.Env w n (scores m) (vertices n m) d t)
    (r : Tournament.Ranks (vertices n m) π t) :
    ∃ e, ExecWithin w (.seq beginScan (.seq code sweep)) s e (10+(b+(48*n+41*m+37))) ∧
      Result G x e ∧ Outside s e (out n m) (4*n+2) := by
  have off := positions (n := n) (m := m)
  have data : Table G x π t := by
    refine ⟨keepSlice cells ?_,r⟩
    intro j hj
    rw [EnergyInput.size] at hj
    change j < m*3+1+(n+1) at hj
    exact (h.frame _ (by omega)).trans (congrFun mem _)
  obtain ⟨e,next,res,rest⟩ := sweep_spec sorted nonconst space h.toHeader data
  exact ⟨_,init.within.seq (run.seq next),res,
    fun j hj => (rest _ hj).trans ((h.frame _ (by omega)).trans (congrFun mem _))⟩

theorem scan_spec (sorted : Monotone (x ∘ π)) (nonconst : ∃ i j, x i < x j)
    (space : Space w n m) (table : Table G x π s) :
    ∃ t, ExecWithin w scan s t (scanTime n m) ∧ Result G x t ∧ Outside s t (out n m) (4*n+2) := by
  obtain ⟨d,init,h,mem⟩ := begin_spec table.input space
  obtain ⟨e,run,env,_⟩ := Tournament.setup_spec h
  have keep : e.mem = s.mem := by
    have frame := Frame.of_no_store run.within (by simp [Tournament.setup])
    exact frame.mem_eq.trans mem
  have r : Tournament.Ranks (vertices n m) π e :=
    ⟨fun i => (congrFun keep _).trans (table.order.vertex i),
      fun i => (congrFun keep _).trans (table.order.rank i)⟩
  obtain ⟨_,all,res,rest⟩ := finish space sorted nonconst table.input init mem run.within env r
  exact ⟨_,all.mono (by unfold scanTime; omega),res,rest⟩

theorem program_spec (nonconst : ∃ i j, x i < x j) (space : Space w n m)
    (cells : OutputsSlice s.mem 0 (request G x).cells) :
    ∃ t, ExecWithin w program s t (time n m) ∧ Result G x t ∧ Outside s t (out n m) (4*n+2) := by
  obtain ⟨d,init,h,mem⟩ := begin_spec cells space
  obtain ⟨e,run,env,π,sorted,r⟩ :=
    Tournament.sort_spec h (v := x) (fun i => (congrFun mem _).trans (keys cells i))
  obtain ⟨_,all,res,rest⟩ := finish space sorted nonconst cells init mem run env r
  exact ⟨_,all.mono (by rw [Tournament.sort_bound]; unfold time; omega),res,rest⟩


end
end GraphAlgorithms.Sweep

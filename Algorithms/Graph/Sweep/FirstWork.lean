import Algorithms.Machine.Algebraic.Search
import Algorithms.Graph.Sweep.FirstScan
import Algorithms.Graph.Sweep.Scan

namespace GraphAlgorithms.Sweep
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
variable {n m w i j k p : ℕ} {G : Graph n m} {x : Vec n} {π : Order n} {s d t : D} {A : ℝ}

def ordered : Block := .seq beginScan <| .seq Tournament.sort <| .seq prefixCosts <|
  .seq firstGap <| .seq writeSide (storeAt 2 19 16 2)

def orderedTime (n m : ℕ) := 109*n+41*m+19*(n*Nat.log 2 n)+61

abbrev orderedEnc : ValueEncoding real (EnergyInput × ℝ) :=
  encProd HasValueEncoding.encoding encReal

/-- A threshold bound follows the ordinary graph and score vector in
memory. The scan returns the empty indicator if there is no winner. -/
theorem ordered_spec (pos : 0 < n) (space : Space w n m)
    (input : OutputsSlice s.mem 0 (orderedEnc.encode (request G x,A))) :
    ∃ t, ExecWithin w ordered s t (orderedTime n m) ∧
      ∃ (π : Order n) (p : ℕ), Monotone (x ∘ π) ∧ First G x π A (n-1) p ∧
        slice 19 vectorEnc w (List.ofFn (Cut.indicator (side π p))) t := by
  have off := positions (n := n) (m := m)
  have room := space.2
  have size : (request G x).cells.length = out n m := by
    rw [EnergyInput.size]; change m*3+1+(n+1) = _; omega
  obtain ⟨cells,bound⟩ := MatrixAlgorithms.split (l := (request G x).cells) (r := [.inr A]) input
  rw [size,zero_add,outputsSlice_cons] at bound
  obtain ⟨d,init,h,mem⟩ := begin_spec cells space
  obtain ⟨e,sort,env,π,sorted,r⟩ :=
    Tournament.sort_spec h (v := x) (fun i => (congrFun mem _).trans (keys cells i))
  have low (j) (hj : j ≤ out n m) : e.mem j = s.mem j :=
    (env.frame _ (by omega)).trans (congrFun mem _)
  have data : Table G x π e := ⟨keepSlice cells (fun i hi => low _ (by omega)),r⟩
  obtain ⟨f,prep,args,table,rest⟩ := prefixCosts_spec space env.toHeader data
  obtain ⟨g,scan,hg,eq,p,best,win⟩ := firstGap_spec space args table pos
    ((rest _ (by omega)).trans ((low _ le_rfl).trans bound.1))
  have := best.le
  obtain ⟨u,write,ans,_,len,_,key,old⟩ :=
    writeSide_spec space hg (table.keep eq).order win (by omega)
  have put := exec_storeWordAt (tmp := 19) key len (by omega : scores m+n < 2^w)
    (by decide) len (by omega)
  let t := (u.set 19 (.inl (out n m))).write (out n m) (.inl n)
  refine ⟨t,(init.within.seq (sort.seq (prep.within.seq (scan.seq
    (write.seq put.within))))).mono ?_,π,p,sorted,best,
    vector_result (p := out n m) rfl (by omega) (Function.update_self ..) ?_⟩
  · rw [Tournament.sort_bound]
    unfold orderedTime
    omega
  · intro i
    change t.mem (vertices n m+i.val) = _
    exact (Function.update_of_ne (by omega : vertices n m+i.val ≠ out n m) _ _).trans (ans i)

def firstResult (b : EnergyInput × ℝ) (y : List ℝ) :=
  ∃ (π : Order b.1.n) (p : ℕ), Monotone (b.1.x ∘ π) ∧
    First b.1.graph b.1.x π b.2 (b.1.n-1) p ∧ y = List.ofFn (Cut.indicator (side π p))

def orderedSize (b : EnergyInput × ℝ) := b.1.m+b.1.n*(1+Nat.log 2 b.1.n)

theorem ordered_work : UniformSearchComputableInOLogWord orderedEnc vectorEnc
    (fun b => 0 < b.1.n) firstResult orderedSize (· + 1) := by
  apply search_work (p := ordered) (ret := 19) (k := 10) (c := 109)
    (T := fun b => orderedTime b.1.n b.1.m) (by decide) (by decide) (by decide)
  · intro b pos w s
    have hw : Cslib.WordRAM.logWidth 8 (orderedSize b) ≤ w :=
      Nat.mul_le_mul_right _ (show 8 ≤ 10 by decide)
    obtain ⟨wide,fit⟩ := space_of_width hw
    rw [orderedSize,Nat.mul_add b.1.n,mul_one] at fit
    have space : Space w b.1.n b.1.m :=
      ⟨wide,by unfold vertices out scores; omega⟩
    obtain ⟨t,run,π,p,sorted,first,ans⟩ := ordered_spec (G := b.1.graph) (x := b.1.x) (A := b.2)
      (s := s) pos space (initial_slice _)
    exact ⟨_,t,⟨π,p,sorted,first,rfl⟩,run,ans⟩
  · intro b _
    rw [orderedSize,orderedTime,Nat.mul_add b.1.n,mul_one]
    omega

end
end GraphAlgorithms.Sweep

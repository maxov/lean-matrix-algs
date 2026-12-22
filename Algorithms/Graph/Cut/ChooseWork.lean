import Algorithms.Graph.Cut.ChooseInput

/-! Compare on the original graph. Return the candidate in case of
equality, even if the two sides have identical score and different bits. -/
namespace GraphAlgorithms.Cut
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {n m w p : ℕ} {s t : D} {G : Graph n m} {S F : Finset (Fin n)}

def pick : Block := replaceIf (.test .lt ![4,12]) 16 13

def winner (G : Graph n m) (S F : Finset (Fin n)) :=
  if expansion G S ≤ expansion G F then S else F

theorem pick_spec (cand : s.regs 12 = .inr (expansion G S))
    (alt : s.regs 4 = .inr (expansion G F))
    (left : s.regs 13 = .inl (first m)) (right : s.regs 16 = .inl (saved n m))
    (a : OutputsSlice s.mem (saved n m) (SideData S))
    (b : OutputsSlice s.mem (first m) (SideData F))
    (fit : saved n m+n < 2^w) :
    ∃ t, Exec w pick s t 2 ∧ slice 16 vectorEnc w (List.ofFn (indicator (winner G S F))) t := by
  have test := lt_eval w alt cand
  unfold saved second at fit
  unfold winner
  by_cases h : expansion G S ≤ expansion G F
  · rw [ite_eq_left h]
    exact ⟨s,.branch_neg (n := 0) (test.trans (by simp [not_lt.mpr h])) .skip,
      vector_result right (by unfold saved second; omega) (vector_slice.mp a).1 (vector_slice.mp a).2⟩
  rw [ite_eq_right h]
  exact ⟨_,.branch_pos (n := 1) (test.trans (by simp [lt_of_not_ge h]))
    (exec_copy left (by omega)),vector_result rfl (by omega) (vector_slice.mp b).1 (vector_slice.mp b).2⟩

def compareSides : Block :=
  .seq ratio <| .seq positions <| .seq relocate <| .seq ratio pick

def chosen (a : Contest) := List.ofFn (indicator (winner a.graph a.candidate a.fallback))

theorem contest_spec (wide : 6 ≤ w)
    (h : OutputsSlice s.mem 0 (contestEnc.encode ⟨n,m,G,S,F⟩))
    (fit : saved n m+n < 2^w) :
    ∃ t, ExecWithin w compareSides s t (34*m+26*n+80) ∧
      slice 16 vectorEnc w (chosen ⟨n,m,G,S,F⟩) t := by
  obtain ⟨a,b⟩ := MatrixAlgorithms.split (l := (membership G S).cells) (r := SideData F) h
  have len (U : Finset (Fin n)) : (membership G U).cells.length = second n m :=
    (membership G U).size
  have room : second n m ≤ 2^w := by unfold saved at fit; omega
  rw [len,zero_add] at b
  obtain ⟨d,score,v,dim,one,base,f⟩ := ratio_spec wide a (by rwa [len])
  obtain ⟨e,loc,ptr,mem⟩ := positions_spec v dim one base fit
  have eq := mem.trans f.mem_eq
  obtain ⟨u,move,data,old,x,l,r⟩ := relocate_spec (F := F) ptr
    (keepSlice a (fun _ _ => congrFun eq _)) (keepSlice b (fun _ _ => congrFun eq _)) fit
  obtain ⟨y,run,alt,_,_,_,k⟩ := ratio_spec wide data (by rwa [len])
  have other := (MatrixAlgorithms.split (l := edges G) (r := SideData F) data).2
  rw [edge_length,zero_add] at other
  obtain ⟨t,done,out⟩ := pick_spec ((k.reg 12 (by decide)).trans x) alt
    ((k.reg 13 (by decide)).trans l) ((k.reg 16 (by decide)).trans r)
    (keepSlice old (fun _ _ => k.mem _ (by simp)))
    (keepSlice other (fun _ _ => k.mem _ (by simp))) fit
  exact ⟨_,(score.seq (loc.within.seq (move.within.seq (run.seq done.within)))).mono (by omega),out⟩

def contestSize (a : Contest) := a.n+a.m+1

theorem contestPath : Realizes compareSides
    (fun w a s => 6 ≤ w ∧ OutputsSlice s.mem 0 (contestEnc.encode a) ∧ saved a.n a.m+a.n < 2^w)
    (slice 16 vectorEnc) chosen (fun a => 34*a.m+26*a.n+80) (fun _ t => ∃ p, t.regs 16 = .inl p) := by
  rintro w ⟨n,m,G,S,F⟩ s ⟨wide,h,fit⟩
  obtain ⟨t,run,out⟩ := contest_spec (G := G) (S := S) (F := F) wide h fit
  exact ⟨_,run,out,_,out.choose_spec.1⟩

theorem contestFit (a : Contest) (wide : Cslib.WordRAM.logWidth 8 (contestSize a) ≤ w) :
    8 ≤ w ∧ saved a.n a.m+a.n < 2^w := by
  obtain ⟨hw,fit⟩ := space_of_width wide
  unfold contestSize at fit
  unfold saved second first
  omega

theorem contestWork : UniformComputableInOLogWord contestEnc vectorEnc chosen contestSize id := by
  apply contestPath.work (k := 8) (c := 81) (by decide) (by decide) (by decide)
  · intro a w wide _
    have := contestFit a wide
    exact ⟨(by decide : 6 ≤ 8).trans this.1,initial_slice _,this.2⟩
  intro a
  unfold id contestSize
  omega

theorem contestTime (a : Contest) (wide : Cslib.WordRAM.logWidth 8 (contestSize a) ≤ w) :
    ∃ j, ExecutesSlice (M := real) w (compareSides.program 16)
      (.initList (.inl 0) (contestEnc.encode a)) (vectorEnc.encode (chosen a)) j ∧
      j ≤ 34*a.m+26*a.n+81 := by
  have fit := contestFit a wide
  exact contestPath.executesSlice (a := a) ⟨(by decide : 6 ≤ 8).trans fit.1,initial_slice _,fit.2⟩
    ((by decide : compareSides.size < 2^8).trans_le
      (Nat.pow_le_pow_right (by decide) fit.1))

end
end GraphAlgorithms.Cut

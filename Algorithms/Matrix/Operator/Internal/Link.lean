import Algorithms.Matrix.Operator.Plan

/-! Link a pair of plans. For composition the second operand is the result
of the first call. For addition the original vector is read again. -/
namespace MatrixAlgorithms.Operator.Plan
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section
variable {m n k p q u v r b w cost tmp depth : ℕ} {s d : D} {a c : Cells}

def first : Block :=
  .seq (.op (.alu .wordAdd 4 ![4,14])) <| .seq (.op (.load 14 7)) <|
    .seq (.op (.alu .wordAdd 7 ![7,1])) (.op (.alu .wordAdd 7 ![7,1]))

def second (feed : Bool) : Block :=
  .seq (.op (.load 3 7)) <| .seq (.op (.alu .wordAdd 4 ![4,14])) <|
  .seq (.op (.copy 5 (if feed then 4 else 5))) <|
  .seq (.op (.copy 2 (if feed then 3 else 2))) <|
  .seq (.op (.alu .wordAdd 4 ![4,3])) <| .seq (.op (.alu .wordAdd 7 ![7,1])) <|
  .seq (.op (.load 3 7)) <| .seq (.op (.alu .wordAdd 7 ![7,1])) (.op (.alu .wordAdd 7 ![7,3]))

theorem first_spec (h : Args s m n p q u) (data : Linked s p k a c)
    (space : Space w m n p q u (link k a c)) (fit : k < 2^w) :
    ∃ t, Exec w first s t 4 ∧ Args t k n (p+2) q (u+m) ∧ SharedRegs s t ∧ t.mem = s.mem := by
  obtain ⟨ha,_,room⟩ := space
  rw [link_length] at ha
  unfold first
  refine ⟨_,thenDo 3 (exec_wordAdd h.dest h.rows room) <|
    thenDo 2 (exec_read (a := p) (v := .inl k) h.matrix data.dim (by omega) (decide_eq_true fit)) <|
    thenDo 1 (exec_wordAdd (u := p) (v := 1) h.matrix h.one (by omega))
      (exec_wordAdd (u := p+1) (v := 1) rfl h.one (by omega)),
    ⟨⟨h.one,h.len⟩,h.zero,rfl,rfl,h.source,rfl⟩,?_,rfl⟩
  intro j hj
  have ne := (by decide : ∀ l : Reg, l = 0 ∨ l = 1 ∨ 15 ≤ l.val →
    l ≠ 4 ∧ l ≠ 7 ∧ l ≠ 14) j hj
  simp [Data.set,ne.1,ne.2.1,ne.2.2]

theorem second_spec (feed : Bool) (h : Args s m n p q u) (data : Linked s p k a c)
    (space : Space w m n p q u (link k a c)) (fit : u+m+k < 2^w) :
    ∃ t, Exec w (second feed) s t 9 ∧
      Args t m (if feed then k else n) (p+2+a.length) (if feed then u+m else q) (u+m+k) ∧
      SharedRegs s t ∧ t.mem = s.mem := by
  obtain ⟨ha,vec,room⟩ := space
  rw [link_length] at ha
  let j := if feed then k else n
  let src := if feed then u+m else q
  have cols : j < 2^w := by unfold j; split <;> omega
  have addr : src < 2^w := by unfold src; split <;> omega
  unfold second
  refine ⟨_,thenDo 8 (exec_read h.matrix data.dim (by omega)
      (decide_eq_true (show k < 2^w by omega))) <|
    thenDo 7 (exec_wordAdd (u := u) (v := m) h.dest h.rows room) <|
    thenDo 6 (exec_copy ?_ addr) <| thenDo 5 (exec_copy ?_ cols) <|
    thenDo 4 (exec_wordAdd (u := u+m) (v := k) rfl rfl fit) <|
    thenDo 3 (exec_wordAdd (u := p) (v := 1) h.matrix h.one (by omega)) <|
    thenDo 2 (exec_read (a := p+1) (v := .inl a.length) rfl data.len (by omega)
      (decide_eq_true (show a.length < 2^w by omega))) <|
    thenDo 1 (exec_wordAdd (u := p+1) (v := 1) rfl h.one (by omega))
      (exec_wordAdd (u := p+2) (v := a.length) rfl rfl (by omega)),
    ⟨⟨h.one,rfl⟩,h.zero,h.rows,rfl,rfl,rfl⟩,?_,rfl⟩
  · cases feed
    · exact h.source
    · rfl
  · cases feed
    · exact h.len
    · rfl
  intro l hl
  have ne := (by decide : ∀ i : Reg, i = 0 ∨ i = 1 ∨ 15 ≤ i.val →
    i ≠ 2 ∧ i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 5 ∧ i ≠ 7) l hl
  simp [Data.set,ne.1,ne.2.1,ne.2.2.1,ne.2.2.2.1,ne.2.2.2.2]

def paired (feed : Bool) (f g : Block) : Block :=
  .seq (Stack.protect (.seq first f)) (Stack.protect (.seq (second feed) g))

/-- The first result survives both calls. Its temporary cells are available
to the second call. Only one nested stack is needed, even for unequal depths. -/
theorem paired_spec {f g : Block} {j tmp' depth' : ℕ}
    {A : Vec n →ₗ[ℝ] Vec k} {B : Vec j →ₗ[ℝ] Vec m} {T : Vec n → ℕ} {U : Vec j → ℕ}
    (feed : Bool) (ha : Certified f (a ++ c) tmp depth A T) (hb : Certified g c tmp' depth' B U)
    {x : Vec n} (y : Vec j) (dim : j = if feed then k else n)
    (input : ∀ t, Holds t q x → Holds t (u+m) (A x) → Holds t (if feed then u+m else q) y)
    (h : Args s m n p q u) (ptr : s.regs 23 = .inl r)
    (room : Room w m n p q u v r b (k + max tmp (m+tmp')) (5 + max depth depth') (link k a c))
    (data : OutputsSlice s.mem p (link k a c)) (vec : Holds s q x) :
    ∃ t, ExecWithin w (paired feed f g) s t (T x+U y+53) ∧
      Holds t (u+m) (A x) ∧ Holds t (u+m+k) (B y) ∧ Args t m n p q u ∧
      Preserves s t ∧ Stable s t (u+m) v r b := by
  have space := room.toSpace
  obtain ⟨⟨mat,src,_⟩,vectors,sep,stack,fit⟩ := room
  rw [link_length] at mat
  have left : ∃ d, ExecWithin w (Stack.protect (.seq first f)) s d (4+T x+20) ∧
      Holds d (u+m) (A x) ∧ Args d m n p q u ∧ Preserves s d ∧ Stable s d (u+m) v r b := by
    apply Stack.protect_spec h ptr space (by omega) sep (by omega) fit
    intro d args sp mem
    have dat := unpack (s := d) (keepSlice data (fun i hi => mem _ (by rw [link_length] at hi; omega)))
    obtain ⟨e,setup,ready,sh,same⟩ := first_spec args dat space (by omega)
    have child : Room w k n (p+2) q (u+m) v (r+5) b tmp depth (a ++ c) :=
      ⟨⟨by rw [List.length_append]; omega,by omega,by omega⟩,by omega,by omega,by omega,fit⟩
    obtain ⟨t,run,out,save,rest⟩ := ha ready ((sh 23 (by decide)).trans sp) child
      (fun i hi => (congrFun same _).trans (dat.both i hi))
      (fun i => (congrFun same _).trans ((mem _ (by omega)).trans (vec i)))
    exact ⟨t,setup.within.seq run,out,sh.trans save.shared,fun i hi => (rest i hi).trans (congrFun same _)⟩
  obtain ⟨d,run₁,ax,args,save,rest⟩ := left
  have dptr := (save 23 (by decide)).trans ptr
  have operand := input d (rest.holds vec (by omega)) ax
  have right : ∃ t, ExecWithin w (Stack.protect (.seq (second feed) g)) d t (9+U y+20) ∧
      Holds t (u+m+k) (B y) ∧ Args t m n p q u ∧ Preserves d t ∧ Stable d t (u+m+k) v r b := by
    apply Stack.protect_spec args dptr space (by omega) sep (by omega) fit
    intro e eargs sp mem
    have dat := unpack (s := e) (keepSlice data (fun i hi => by
      rw [link_length] at hi
      exact (mem _ (by omega)).trans (rest _ (by omega))))
    obtain ⟨l,setup,ready,sh,same⟩ := second_spec feed eargs dat space (by omega)
    rw [← dim] at ready
    have src' : (if feed then u+m else q)+j ≤ u+m+k := by cases feed <;> simp at dim ⊢ <;> omega
    have child : Room w m j (p+2+a.length) (if feed then u+m else q) (u+m+k) v (r+5) b tmp' depth' c :=
      ⟨⟨by omega,src',by omega⟩,by omega,by omega,by omega,fit⟩
    obtain ⟨t,run,out,keep,frame⟩ := hb ready ((sh 23 (by decide)).trans sp) child
      (fun i hi => (congrFun same _).trans (dat.second i hi))
      (fun i => (congrFun same _).trans ((mem _ (by omega)).trans (operand i)))
    exact ⟨t,setup.within.seq run,out,sh.trans keep.shared,fun i hi => (frame i hi).trans (congrFun same _)⟩
  obtain ⟨t,run₂,by',endArgs,keep,final⟩ := right
  exact ⟨t,(run₁.seq run₂).mono (by omega),final.holds ax le_rfl,by',endArgs,
    save.trans keep,rest.trans final (by omega)⟩

end
end MatrixAlgorithms.Operator.Plan

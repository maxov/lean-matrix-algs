import MatrixAlgorithms.Banked.FreivaldsMath

namespace RealRAM.Freivalds
open Random RandomCode Matrix
noncomputable section

structure Input where
  n : ℕ
  A : Dense.Mat n n
  B : Dense.Mat n n
  C : Dense.Mat n n
  k : ℕ

structure Data (a : Input) (s : Memory) : Prop where
  size : s.nat 0 0 = a.n
  cols : s.nat 0 1 = a.n
  count : s.nat 0 2 = a.k
  A : Holds 0 (Dense.flat a.A) s
  B : Holds 5 (Dense.flat a.B) s
  C : Holds 6 (Dense.flat a.C) s

def inputs : Layout Input where
  holds := Data
  total a := by
    exact ⟨⟨fun _ i => if i = 2 then a.k else a.n,fun b => if b = 0 then pad (Dense.flat a.A)
      else if b = 5 then pad (Dense.flat a.B) else pad (Dense.flat a.C)⟩,
      rfl,rfl,rfl,pad_val _,pad_val _,pad_val _⟩
  unique := by
    rintro ⟨n,A,B,C,k⟩ ⟨m,D,E,F,l⟩ s ⟨hn,_,hk,ha,hb,hc⟩ ⟨hm,_,hl,hd,he,hf⟩
    have en : n = m := hn.symm.trans hm
    have ek : k = l := hk.symm.trans hl
    subst m l
    have ea : A = D := Matrix.ext fun i j => (Dense.cell ha i j).symm.trans (Dense.cell hd i j)
    have eb : B = E := Matrix.ext fun i j => (Dense.cell hb i j).symm.trans (Dense.cell he i j)
    have ec : C = F := Matrix.ext fun i j => (Dense.cell hc i j).symm.trans (Dense.cell hf i j)
    rw [ea,eb,ec]

variable {a : Input} {s t : Memory}

theorem Data.keep {b : ℕ} (h : Data a s) (f : ScalarFrame b s t)
    (ne : b ≠ 0 ∧ b ≠ 5 ∧ b ≠ 6) : Data a t := by
  obtain ⟨x,y,z⟩ := ne
  exact ⟨by rw [f.nat,h.size],by rw [f.nat,h.cols],by rw [f.nat,h.count],
    f.keep x.symm h.A,f.keep y.symm h.B,f.keep z.symm h.C⟩

theorem Data.nat {b : ℕ} (h : Data a s) (ne : b ≠ 0) (v : ℕ) : Data a (s.writeNat b 0 v) :=
  ⟨by simp [Memory.writeNat,Ne.symm ne,h.size],by simp [Memory.writeNat,Ne.symm ne,h.cols],
    by simp [Memory.writeNat,Ne.symm ne,h.count],h.A,h.B,h.C⟩

def flag (s : Memory) := s.nat 3 0
def reg (b : ℕ) : NatExpr 0 := .load b (.lit 0)
def setReg (b : ℕ) (x : NatExpr 0) : Program := .storeNat b (.lit 0) x
def never : Test 0 := .lt (.lit 0) (.lit 0)

def sampleBit : RandomCode false := .seq (.bit 2 (.lit 0))
  (.embed (.store 1 (reg 1) (.cast (reg 2)) ;; setReg 1 (.add (reg 1) (.lit 1))))
def generate : RandomCode false := .seq (.embed (setReg 1 (.lit 0))) (.loop (reg 0) never sampleBit)
def genLoop := repeatUntil (never.eval emptyEnv) sampleBit.law

theorem generate_path (h : Data a s) (ω : Tape) (i : ℕ) :
    let r := (generate.law s).walk ω i
    Data a r.1.value ∧ Holds 1 (vector a.n (fun j => ω (i+j))) r.1.value ∧
    flag r.1.value = flag s ∧ r.2 = a.n ∧ r.1.usage.steps = 6 + 21*a.n := by
  let v := vector a.n (fun j => ω (i+j))
  let I := fun (j : ℕ) (t : Memory) => Data a t ∧ flag t = flag s ∧ t.nat 1 0 = j ∧
    ∀ l : Fin a.n, l.val < j → t.scalar 1 l = v l
  have aux (k j : ℕ) (eq : j+k = a.n) (t : Memory) (ht : I j t) :
      let r := (genLoop k t).walk ω (i+j)
      I a.n r.1.value ∧ r.2 = k ∧ r.1.usage.steps = 21*k := by
    induction k generalizing j t with
    | zero => rw [add_zero] at eq; exact ⟨eq ▸ ht,rfl,rfl⟩
    | succ k ih =>
      let b := (ω (i+j)).toNat
      let u := ((t.writeNat 2 0 b).write 1 j b).writeNat 1 0 (j+1)
      have hu : I (j+1) u := by
        obtain ⟨g,f,_,p⟩ := ht
        refine ⟨((g.nat (b := 2) (by decide) b).keep
          ((ScalarFrame.refl 1 _).write j b) (by decide)).nat (by decide) _,
          by simp [flag,u,Memory.writeNat,Memory.write]; exact f,by simp [u,Memory.writeNat],?_⟩
        intro l hl
        change ((t.writeNat 2 0 b).write 1 j b).scalar 1 l = _
        rw [read_write]
        split
        next e => unfold b; rw [← e]; rfl
        exact p l (by omega)
      have bit : ((sampleBit.law t).walk ω (i+j)).1.value = u ∧
          ((sampleBit.law t).walk ω (i+j)).1.usage.steps = 15 ∧
          ((sampleBit.law t).walk ω (i+j)).2 = 1 := by
        cases he : ω (i+j) <;> simp [sampleBit,law,chain_walk,Tree.walk,he,u,b,run,setReg,
          reg,ScalarExpr.eval,NatExpr.eval,ScalarExpr.read,NatExpr.read,Memory.writeNat,
          Memory.write,ht.2.2.1,Usage.append,NatExpr.cost,ScalarExpr.cost]
      obtain ⟨g,d,c⟩ := ih (j+1) (by omega) u hu
      unfold genLoop
      rw [repeatUntil,ite_eq_right (by change ¬ false = true; decide)]
      simp only [charge_walk,chain_walk,bit.1,Usage.append,bit.2.1,bit.2.2,add_assoc i j 1]
      refine ⟨g,?_,?_⟩
      · rw [add_comm]; exact congrArg (· + 1) d
      change 4 + (15 + (2 + (Tree.walk ω (i+(j+1)) (genLoop k u)).1.usage.steps)) = _
      rw [c]; omega
  let t := s.writeNat 1 0 0
  have ht : I 0 t := ⟨h.nat (by decide) _,by simp [t,flag,Memory.writeNat],
    by simp [t,Memory.writeNat],fun _ l => by omega⟩
  obtain ⟨⟨g,f,_,p⟩,d,c⟩ := aux a.n 0 (zero_add _) t ht
  have size : (reg 0).read emptyEnv (run (setReg 1 (.lit 0)) emptyEnv s).value = a.n := ht.1.size
  simp only [generate,law,chain_walk,Tree.walk,charge_walk,zero_add,add_zero,NatExpr.eval,size]
  refine ⟨g,fun j => p j j.isLt,f,d,?_⟩
  change 3 + (3 + (Tree.walk ω (i+0) (genLoop a.n t)).1.usage.steps) = _
  rw [c]; omega

def compareRows : Program := .forRange (.load 0 (.lit 0))
  (.branch (.equal (.load 4 (.index 0)) (.load 7 (.index 0)))
    .skip (.storeNat 3 (.lit 0) (.lit 1)))

theorem comparison (h : Data a s) (hs : flag s = 0) (x y : Vec a.n)
    (hx : Holds 4 x s) (hy : Holds 7 y s) :
    Hoare compareRows (· = s)
      (fun t => Data a t ∧ flag t ≤ 1 ∧ (flag t = 0 ↔ x = y)) (3 + a.n*11) := by
  let I := fun j t => Data a t ∧ Holds 4 x t ∧ Holds 7 y t ∧ flag t ≤ 1 ∧
    (flag t = 0 ↔ ∀ l : Fin a.n, l.val < j → x l = y l)
  apply (Hoare.loop_const (P := (· = s)) (e := emptyEnv)
    (p := (Code.branch (.equal (.load 4 (.index 0)) (.load 7 (.index 0)))
      .skip (.storeNat 3 (.lit 0) (.lit 1)) : Cmd 1)) (.load 0 (.lit 0)) a.n I 9 ?_ ?_).post
  · rintro t ⟨g,_,_,f,ok⟩
    exact ⟨g,f,ok.trans ⟨fun p => funext fun i => p i i.isLt,by rintro rfl _ _; rfl⟩⟩
  · rintro _ rfl
    exact ⟨h.size,h,hx,hy,by omega,by simp [hs]⟩
  intro j hj
  let i : Fin a.n := ⟨j,hj⟩
  rintro t ⟨g,u,v,f,ok⟩
  have eq : t.scalar 4 j = x i := u i
  have eq' : t.scalar 7 j = y i := v i
  simp only [run,Test.eval,Test.read,ScalarExpr.read,NatExpr.read,push,Fin.cases_zero,
    eq,eq',decide_eq_true_eq]
  split
  next e =>
    refine ⟨⟨g,u,v,f,ok.trans ⟨?_,fun p l hl => p l (by omega)⟩⟩,by change 6 + 0 ≤ 9; decide⟩
    intro p l hl
    by_cases d : l.val = j
    · exact (show l = i from Fin.ext d).symm ▸ e
    exact p l (by omega)
  next e =>
    refine ⟨⟨g.nat (b := 3) (by decide) 1,u,v,?_,?_⟩,le_rfl⟩
    · change flag (t.writeNat 3 0 1) ≤ 1; simp [flag,Memory.writeNat]
    change flag (t.writeNat 3 0 1) = 0 ↔ _
    simp only [flag,Memory.writeNat,Function.update_self,one_ne_zero,false_iff]
    exact fun p => e (p i (Nat.lt_succ_self _))

end
end RealRAM.Freivalds

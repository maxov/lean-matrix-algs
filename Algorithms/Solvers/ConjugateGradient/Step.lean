import Algorithms.Solvers.ConjugateGradient.Input

/-! One conjugate gradient pass with three reused vector buffers. -/
noncomputable section
namespace MatrixAlgorithms.ConjugateGradient.RAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel Operator

variable {F G : Shape} (A : Family F) (B : Family G) (z : Input F G)
  {s : D} {w i : ℕ} {v : ConjugateGradient.State ℝ (Vec z.n)}

def choose : Block :=
  .seq (Preconditioned.applyB B) <| .seq (inner 22 23) <| .seq (quotient 11 15) <|
    .seq (.op (.copy 15 11)) (combine true 21 23)

def prepared (v : ConjugateGradient.State ℝ (Vec z.n)) :=
  {v with p := direction (B.action z.d) v, prev := gain (B.action z.d) v}

theorem choose_spec (start : Resident A B z w i v s) :
    ∃ t, ExecWithin w (choose B) s t (B.cost z.d v.r + 20*z.n+23) ∧
      Resident A B z w i (prepared B z v) t ∧ Changes A B z s t := by
  obtain ⟨h,hx,hr,hp⟩ := start
  obtain ⟨off,img,res,_⟩ := offsets A.toStorage B.toStorage z
  have room : limit A B z < 2^w := h.room
  unfold limit at room
  have dim : (z.request v.prev).n = z.n := rfl
  have sep : (buf A B z).aux + (B.cells z.d).length < (buf A B z).image := h.sep.2.2.2.1
  obtain ⟨d,run,_,br,keep,rest⟩ := Implements.invoke_spec (B.correct z.d)
    h.toHeader h.rows h.precond h.res h.corr (by decide) (by decide) (by decide)
    (show Space w z.n z.n _ _ _ _ from ⟨by omega,res.le,room⟩) h.aux hr
  have hd := h.keep keep (Preconditioned.writes_frame rest (.inr ⟨by omega,le_rfl⟩))
  have rd : Holds d (buf A B z).residual v.r := fun j => (rest _ (by omega)).trans (hr j)
  obtain ⟨e,product,g,kept,mem⟩ := inner_spec hd.toHeader hd.res hd.corr
    (by decide) (by decide) (by omega) room rd br
  have he := hd.retain kept fun j _ => congrFun mem j
  obtain ⟨f,div,beta,k,saved,me⟩ := quotient_spec (w := w) g he.rate (by decide) (by decide)
  have hf := he.retain k fun j _ => congrFun me j
  let a := gain (B.action z.d) v
  let u := f.set 15 (.inr a)
  have hu : Fixed A B z w i a u := update_gain hf a
  have store : Exec w (.op (.copy 15 11)) f u 1 := exec_realCopy (saved.trans g)
  have md : u.mem = d.mem := me.trans mem
  obtain ⟨t,mix,out,pres,_,past⟩ := combine_spec true hu.toHeader hu.img hu.corr
    (s := u) (a := a / v.prev) (x := v.p) (y := B.action z.d v.r) beta hu.saveImg.1
    (by decide) (by omega) room (by omega)
    (fun j => (congrFun md _).trans ((rest _ (by omega)).trans (hp j)))
    (fun j => (congrFun md _).trans (br j))
  have ht := hu.keep pres (Preconditioned.writes_frame past (.inr ⟨le_rfl,by omega⟩))
  refine ⟨_,(run.seq (product.seq (div.within.seq (store.within.seq mix)))).mono (by omega),
    ⟨ht,?_,?_,out⟩,⟨by simp,?_⟩⟩
  · exact fun j => (past _ (by omega)).trans ((congrFun md _).trans ((rest _ (by omega)).trans (hx j)))
  · exact fun j => (past _ (by omega)).trans ((congrFun md _).trans (rd j))
  intro j hj
  simp only [Preconditioned.writable,Set.mem_union,Set.mem_Ico,Input.request] at hj
  exact (past _ (by omega)).trans ((congrFun md _).trans (rest _ (by omega)))

def advance : Block :=
  .seq (Preconditioned.applyA A 21 23) <| .seq (inner 23 21) <| .seq (quotient 15 11) <|
    .seq (combine false 1 21) <| .seq (.op (.alu .neg 6 ![6])) (combine false 22 23)

def moved (v : ConjugateGradient.State ℝ (Vec z.n)) :=
  finish dotProduct v v.prev v.p (A.action z.a v.p)

theorem advance_spec (start : Resident A B z w i v s) :
    ∃ t, ExecWithin w (advance A) s t (A.cost z.a v.p + 31*z.n+29) ∧
      Resident A B z w i (moved A z v) t ∧ Changes A B z s t := by
  obtain ⟨h,hx,hr,hp⟩ := start
  obtain ⟨off,img,res,_⟩ := offsets A.toStorage B.toStorage z
  have room : limit A B z < 2^w := h.room
  unfold limit at room
  have dim : (z.request v.prev).n = z.n := rfl
  have sep : (buf A B z).mat + (A.cells z.a).length < (buf A B z).image := h.sep.2.2.1
  obtain ⟨d,run,_,ap,keep,rest⟩ := Implements.invoke_spec (A.correct z.a)
    h.toHeader h.rows h.mat h.img h.corr (by decide) h.saveImg.1 (by decide)
    (show Space w z.n z.n _ _ _ _ from ⟨by omega,by omega,room⟩) h.data hp
  have hd := h.keep keep (Preconditioned.writes_frame rest (.inr ⟨by omega,le_rfl⟩))
  have pd : Holds d (buf A B z).image v.p := fun j => (rest _ (by omega)).trans (hp j)
  obtain ⟨e,product,den,kept,mem⟩ := inner_spec hd.toHeader hd.corr hd.img
    (by decide) h.saveImg.1 room (by omega) ap pd
  have he := hd.retain kept fun j _ => congrFun mem j
  obtain ⟨f,div,a,k,_,me⟩ := quotient_spec (w := w) he.rate den (by decide) (by decide)
  have hf := he.retain k fun j _ => congrFun me j
  have md := me.trans mem
  let α := v.prev / Chebyshev.energy (A.action z.a) v.p
  obtain ⟨u,first,out,pres,coef,past⟩ := combine_spec false hf.toHeader
    (p := 1) (x := v.x) (y := v.p) (a := α) hf.cur hf.img a hf.saveCur.1 hf.saveImg.1
    (by omega : 1+z.n < 2^w) (by omega) (by omega)
    (fun j => (congrFun md _).trans ((rest _ (by omega)).trans (hx j)))
    (fun j => (congrFun md _).trans (pd j))
  have hu := hf.keep pres (Preconditioned.writes_frame past (.inl rfl))
  let l := u.set 6 (.inr (-α))
  have neg : Exec (M := real) w (.op (.alu .neg 6 ![6])) u l 1 := exec_neg coef
  have hl := hu.retain (preserves neg.within rfl) fun _ _ => rfl
  obtain ⟨t,last,r,save,_,endmem⟩ := combine_spec false hl.toHeader hl.res hl.corr
    (s := l) (a := -α) (x := v.r) (y := A.action z.a v.p) rfl (by decide)
    (by decide) (by omega) room (by omega)
    (fun j => (past _ (by omega)).trans ((congrFun md _).trans ((rest _ (by omega)).trans (hr j))))
    (fun j => (past _ (by omega)).trans ((congrFun md _).trans (ap j)))
  have ht := hl.keep save (Preconditioned.writes_frame endmem (.inr ⟨by omega,by omega⟩))
  change Holds t (buf A B z).residual (v.r + (-α) • A.action z.a v.p) at r
  rw [neg_smul, ← sub_eq_add_neg] at r
  refine ⟨_,(run.seq (product.seq (div.within.seq (first.seq (neg.within.seq last))))).mono
    (by omega),⟨ht,?_,r,?_⟩,⟨by simp,?_⟩⟩
  · exact fun j => (endmem _ (by omega)).trans (out j)
  · exact fun j => (endmem _ (by omega)).trans
      ((past _ (by omega)).trans ((congrFun md _).trans (pd j)))
  intro j hj
  simp only [Preconditioned.writable,Set.mem_union,Set.mem_Ico,Input.request] at hj
  have zero : (buf A B z).out = 0 := rfl
  exact (endmem _ (by omega)).trans ((past _ (by omega)).trans
    ((congrFun md _).trans (rest _ (by omega))))

def body : Block :=
  .seq (choose B) (.seq (advance A) (.op (.alu .wordAdd 17 ![17,1])))

def cost (i : ℕ) :=
  let v := current A B z i
  B.cost z.d v.r + A.cost z.a (direction (B.action z.d) v)

def invariant (i w : ℕ) := Resident A B z w i (current A B z i)

theorem body_spec (lt : i < z.k) (start : invariant A B z i w s) :
    ∃ t, ExecWithin w (body A B) s t (cost A B z i + 51*z.n+53) ∧
      invariant A B z (i+1) w t ∧ Changes A B z s t := by
  obtain ⟨d,first,chosen,fr⟩ := choose_spec A B z start
  obtain ⟨e,last,done,ft⟩ := advance_spec A B z chosen
  let t := e.set 17 (.inl (i+1))
  have inc : Exec (M := real) w (.op (.alu .wordAdd 17 ![17,1])) e t 1 :=
    exec_wordAdd done.fixed.idx done.fixed.one (Nat.lt_of_le_of_lt lt done.fixed.fits)
  refine ⟨t,(first.seq (last.seq inc.within)).mono ?_,?_,⟨by simp,(fr.trans ft).mem⟩⟩
  · unfold cost prepared
    dsimp only
    omega
  unfold invariant current
  rw [iterate_succ]
  exact ⟨increment done.fixed,done.vector,done.residual,done.search⟩

end MatrixAlgorithms.ConjugateGradient.RAM

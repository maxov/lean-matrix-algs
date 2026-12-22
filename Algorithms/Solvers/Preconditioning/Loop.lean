import Algorithms.Solvers.Preconditioning.Step

/-! Runtime iteration counts and query-dependent prices. The loop
invariant records the boundaries of the executed calls, so there is
one pair of calls for every index strictly below the runtime count. -/
namespace MatrixAlgorithms.Preconditioned
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Operator
noncomputable section

variable {F G : Shape} (A : Family F) (B : Family G) (reuse : Bool) (z : Input F G) (buf : Buffers)

def iterate (i : ℕ) := richardson (A.action z.a) (B.action z.d) z.b z.x z.rate i
def solve := List.ofFn (iterate A B z z.k)

def inc : Block := .op (.alu .wordAdd 17 ![17,1])
def body (cur img : Reg) : Block := .seq (iteration A B cur img) inc
def loop (cur img : Reg) : Block := .loop (belowLength 17 16) (body A B cur img)
def program : Block := .seq (setup reuse) (loop A B 1 21)

def fees := ∑ i ∈ Finset.range z.k, (work A B z (iterate A B z i) + 1 + 2)
def budget := fees A B z + 23

theorem zero_iterations (h : z.k = 0) : solve A B z = List.ofFn z.x ∧ budget A B z = 23 := by
  simp [solve,iterate,richardson,budget,fees,h]

theorem zero_dimension (h : z.n = 0) : solve A B z = List.ofFn z.x := by
  have : IsEmpty (Fin z.n) := h ▸ inferInstanceAs (IsEmpty (Fin 0))
  exact congrArg List.ofFn (Subsingleton.elim _ _)

theorem one (h : z.k = 1) : solve A B z = List.ofFn (step A B z z.x) := by
  rw [solve,h]; rfl

theorem two (h : z.k = 2) : solve A B z = List.ofFn (step A B z (step A B z z.x)) := by
  rw [solve,h]; rfl

/-- A sequence of actual execution boundaries. This concerns the two
linked calls in the body, independently of each operator's internal code. -/
def History (w i : ℕ) (start last : D) : Prop :=
  ∃ states : ℕ → D, states 0 = start ∧ states i = last ∧
    ∀ j < i, ∃ d, Calls A B z buf w (iterate A B z j) (states j) d ∧
      Exec w inc d (states (j+1)) 1

def invariant (start : D) (i : ℕ) : Rep real 24 (Vec z.n) := fun w x s =>
  live A B z buf i w x s ∧ x = iterate A B z i ∧ History A B z buf w i start s

theorem body_spec (start : D) (i : ℕ) (hi : i < z.k) :
    Realizes (body A B buf.curReg buf.imgReg) (invariant A B z buf start i) (invariant A B z buf start (i+1))
      (step A B z) (fun x => work A B z x + 1) (Changes z buf) := by
  rintro w _ s ⟨h,rfl,states,init,last,history⟩
  obtain ⟨d,sites,⟨hd,next⟩,fr⟩ := calls A B z buf h
  have run := sites.exec A B z buf
  let t := d.set 17 (.inl (i+1))
  have count : Exec w inc d t 1 :=
    exec_wordAdd hd.idx hd.one (Nat.lt_of_le_of_lt hi hd.fits)
  refine ⟨t,run.seq count.within,⟨⟨?_,next⟩,?_,?_⟩,⟨by simp,fr.mem⟩⟩
  · exact ⟨⟨⟨hd.zero,hd.one,hd.rows⟩,hd.rate,hd.count,rfl,hd.mat,hd.precond,hd.rhs,
      (Function.update_of_ne hd.saveCur.2 _ _).trans hd.cur,
      (Function.update_of_ne hd.saveImg.2 _ _).trans hd.img,hd.res,hd.corr⟩,
      hd.len,hd.right,hd.data,hd.aux,hd.room,hd.fits,hd.sep,hd.saveCur,hd.saveImg⟩
  · unfold iterate richardson
    rw [Function.iterate_succ_apply']
    rfl
  refine ⟨Function.update states (i+1) t,by simp [init],by simp,?_⟩
  intro j hj
  rw [Function.update_of_ne (by omega : j ≠ i+1)]
  by_cases eq : j = i
  · subst j
    rw [last,Function.update_self]
    exact ⟨d,sites,count⟩
  rw [Function.update_of_ne (by omega : j+1 ≠ i+1)]
  exact history j (by omega)

theorem loop_spec {s : D} {w : ℕ} (h : live A B z buf 0 w z.x s) :
    ∃ t, ExecWithin w (loop A B buf.curReg buf.imgReg) s t (fees A B z+2) ∧
      live A B z buf z.k w (iterate A B z z.k) t ∧
      History A B z buf w z.k s t ∧ Changes z buf s t := by
  have spec := Realizes.foldRange (body := body A B buf.curReg buf.imgReg) (c := belowLength 17 16)
    (m := z.k) (invariant A B z buf s) (fun x _ => step A B z x)
    (fun _ x => work A B z x + 1)
    (fun i w x d le h => belowLength_eval h.1.1.fits le h.1.1.idx h.1.1.count)
    (body_spec A B z buf s) Frame.refl (fun _ _ _ h g => h.trans g)
  obtain ⟨t,run,⟨live',eq,hist⟩,fr⟩ :=
    spec w z.x s ⟨h,rfl,fun _ => s,rfl,rfl,by simp⟩
  rw [eq] at live'
  refine ⟨t,?_,live',hist,fr⟩
  simp only [List.foldl_const,List.length_range] at run
  exact run

theorem program_spec {w : ℕ} {s : D} (zero : s.regs 0 = .inl 0)
    (stored : OutputsSlice s.mem 0 ((enc A B).encode z))
    (room : correction A B reuse z+z.n < 2^w) (fits : z.k < 2^w) :
    ∃ d t, Exec w (setup reuse) s d 20 ∧ ExecWithin w (loop A B 1 21) d t (fees A B z+2) ∧
      History A B z (standard A B reuse z) w z.k d t ∧ slice 0 vectorEnc w (solve A B z) t ∧
      Changes z (standard A B reuse z) s t := by
  obtain ⟨d,start,ready,mem⟩ := setup_spec A B reuse z zero stored room fits
  obtain ⟨t,run,⟨h,out⟩,hist,fr⟩ := loop_spec A B z (standard A B reuse z) ready
  exact ⟨d,t,start,run,hist,vector_result h.zero (by omega) h.len out,
    ⟨by simp,fun j hj => (fr.mem _ hj).trans (congrFun mem _)⟩⟩

theorem envelope (a b : ℕ)
    (ha : ∀ i < z.k, A.cost z.a (iterate A B z i) ≤ a)
    (hb : ∀ i < z.k, B.cost z.d (z.b-A.action z.a (iterate A B z i)) ≤ b) :
    budget A B z ≤ z.k*(a+b+21*z.n+23)+23 := by
  unfold budget fees
  apply Nat.add_le_add_right
  rw [← Finset.card_range z.k,← smul_eq_mul,← Finset.sum_const,Finset.card_range]
  apply Finset.sum_le_sum
  intro i hi
  have := ha i (Finset.mem_range.mp hi)
  have := hb i (Finset.mem_range.mp hi)
  unfold work
  omega

end
end MatrixAlgorithms.Preconditioned

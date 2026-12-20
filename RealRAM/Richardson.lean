import RealRAM.Combinators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Sqrt

namespace RealRAM
noncomputable section

def richardson {n : ℕ} (A B : Vec n → Vec n) (b x : Vec n) (η : ℝ) (k : ℕ) :=
  (fun v => v + η • B (b - A v))^[k] x

namespace Richardson
variable {F G : Family}

/-- A joint header encoding is required, since unrelated sparse lists
might otherwise both demand the same index arrays. -/
structure System (F G : Family) where
  A : Operator F 0
  B : Operator G 5
  joint : ∀ {n} (a : F n n) (b : G n n) (k : ℕ), ∃ m v w,
    m 0 0 = n ∧ m 0 1 = n ∧ m 0 3 = k ∧ A.storage.cells a m v ∧ B.storage.cells b m w

structure Input (F G : Family) where
  n : ℕ
  a : F n n
  d : G n n
  b : Vec n
  x : Vec n
  η : ℝ
  k : ℕ

variable (S : System F G)

def solve (z : Input F G) : Packed :=
  ⟨z.n,richardson (S.A.action z.a) (S.B.action z.d) z.b z.x z.η z.k⟩

def step (z : Input F G) : Input F G :=
  { z with x := z.x + z.η • S.B.action z.d (z.b - S.A.action z.a z.x) }

theorem trajectory (z : Input F G) (i : ℕ) :
    (step S)^[i] z = { z with x := richardson (S.A.action z.a) (S.B.action z.d) z.b z.x z.η i } := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih]
    unfold richardson
    rw [Function.iterate_succ_apply']
    rfl

structure Fixed (z : Input F G) (s : Memory) : Prop where
  rows : s.nat 0 0 = z.n
  cols : s.nat 0 1 = z.n
  count : s.nat 0 3 = z.k
  mat : S.A.storage.cells z.a s.nat (s.scalar 0)
  pre : S.B.storage.cells z.d s.nat (s.scalar 5)
  rhs : Holds 2 z.b s
  rate : s.scalar 6 0 = z.η

/-- The persistent matrices, right side and rate are live for the entire loop. -/
abbrev Available (o : ℕ) := 0 ≠ o ∧ 5 ≠ o ∧ 2 ≠ o ∧ 6 ≠ o

/-- Logical vector names, each occupying n cells. Allocation never uses n. -/
inductive Temp where | image | residual | correction

abbrev Valid (bank : Temp → ℕ) :=
  (∀ t, Available (bank t) ∧ 1 ≠ bank t) ∧ bank .residual ≠ bank .correction

structure Placement where
  bank : Temp → ℕ
  valid : Valid bank

def allocate (reuse : Bool) : Placement where
  bank
    | .image => 3
    | .residual => if reuse then 3 else 7
    | .correction => 4
  valid := by
    constructor
    · intro t; cases t <;> cases reuse <;> decide
    · cases reuse <;> decide

theorem Fixed.keep {S : System F G} {z : Input F G} {s t : Memory} {o : ℕ}
    (h : Fixed S z s) (f : ScalarFrame o s t) (ok : Available o) :
    Fixed S z t := by
  constructor
  · rw [f.nat,h.rows]
  · rw [f.nat,h.cols]
  · rw [f.nat,h.count]
  · rw [f.nat,f.scalar 0 ok.1]; exact h.mat
  · rw [f.nat,f.scalar 5 ok.2.1]; exact h.pre
  · exact f.keep ok.2.2.1 h.rhs
  · rw [f.scalar 6 ok.2.2.2,h.rate]

def inputs : Layout (Input F G) where
  holds z s := Fixed S z s ∧ Holds 1 z.x s
  total z := by
    obtain ⟨m,v,w,hr,hc,hk,a,b⟩ := S.joint z.a z.d z.k
    refine ⟨⟨m,fun i => if i = 0 then v else if i = 5 then w else if i = 1 then pad z.x
      else if i = 2 then pad z.b else fun _ => z.η⟩,
      ⟨hr,hc,hk,a,b,fun i => ?_,rfl⟩,fun i => ?_⟩ <;> simp
  unique := by
    rintro ⟨n,a,d,b,x,e,k⟩ ⟨l,u,v,c,y,f,j⟩ s ⟨⟨hn,_,hk,ha,hd,hb,he⟩,hx⟩
      ⟨⟨hl,_,hj,hu,hv,hc,hf⟩,hy⟩
    have eq : n = l := hn.symm.trans hl
    subst l
    have ek : k = j := hk.symm.trans hj
    have ee : e = f := he.symm.trans hf
    rw [S.A.storage.unique a u _ _ ha hu,S.B.storage.unique d v _ _ hd hv,
      Holds.unique b c s hb hc,Holds.unique x y s hx hy,ek,ee]

def outputs := vectorLayout 1

def body (p : Placement) :=
  S.A.code 1 (p.bank .image) ;; Body.minus.zip 2 (p.bank .image) 6 (p.bank .residual) ;;
  S.B.code (p.bank .residual) (p.bank .correction) ;; Body.axpy.zip 1 (p.bank .correction) 6 1

def work (z : Input F G) :=
  S.A.cost z.a z.x + ((3 + z.n * 9) + (S.B.cost z.d (z.b - S.A.action z.a z.x) + (3 + z.n * 12)))

def update (p : Placement) : Realization (inputs S) (inputs S) (GraphOf (step S)) false :=
  (Algorithm.ofHoare (T := work S) (body S p) (by
    intro z
    apply liftHoare
    rintro s ⟨h,x⟩
    obtain ⟨im,xi⟩ := p.valid.1 .image
    obtain ⟨res,xr⟩ := p.valid.1 .residual
    obtain ⟨corr,xc⟩ := p.valid.1 .correction
    apply (S.A.call (src := 1) (dst := p.bank .image) z.a z.x s im.1 xi
      h.rows h.cols h.mat x).bind
    rintro t ⟨f,y⟩
    have ht := h.keep f im
    apply (Body.minus.zip_spec 2 (p.bank .image) 6 (p.bank .residual) z.b (S.A.action z.a z.x) z.η t
      res.2.2.2 ht.rows ht.rhs y ht.rate).bind
    rintro u ⟨g,r⟩
    have hu := ht.keep g res
    apply (S.B.call (src := p.bank .residual) (dst := p.bank .correction) z.d (z.b - S.A.action z.a z.x) u
      corr.2.1 p.valid.2 hu.rows hu.cols hu.pre r).bind
    rintro v ⟨l,q⟩
    have hv := hu.keep l corr
    apply (Body.axpy.zip_spec 1 (p.bank .correction) 6 1 z.x _ z.η v (by decide) hv.rows
      (l.keep xc (g.keep xr (f.keep xi x))) q hv.rate).post
    rintro w ⟨j,out⟩
    have hw := hv.keep j (by decide)
    exact ⟨⟨hw.rows,hw.cols,hw.count,hw.mat,hw.pre,hw.rhs,hw.rate⟩,out⟩)).realize

def loop (p : Placement) : Realization (inputs S) (inputs S)
    (GraphOf fun z => (step S)^[z.k] z) false :=
  (update S p).iterate (.load 0 (.lit 3)) Input.k (fun _ _ h => h.1.count)

def constructAt (p : Placement) : Realization (inputs S) outputs (GraphOf (solve S)) false :=
  ((loop S p).impl.view outputs (GraphOf (solve S)) (by
    rintro z _ s t _ _ rfl h
    dsimp only at h
    rw [trajectory] at h
    exact ⟨_,rfl,h.1.rows,h.2⟩)).realize

def construct := constructAt S (allocate true)

theorem placementIndependent (p : Placement) :
    (constructAt S p).time = (construct S).time := rfl

theorem emitted : (construct S).impl.program = Code.times (.load 0 (.lit 3)) (body S (allocate true)) := rfl

theorem exactBudget (z : Input F G) : (construct S).time z =
    3 + ∑ i ∈ Finset.range z.k, (work S ((step S)^[i] z) + 2) := rfl

def budget (z : Input F G) (a b : ℕ) := 3 + z.k * (a + b + 21 * z.n + 8)

theorem envelope (z : Input F G) (a b : ℕ)
    (ha : ∀ i < z.k, S.A.cost z.a
      (richardson (S.A.action z.a) (S.B.action z.d) z.b z.x z.η i) ≤ a)
    (hb : ∀ i < z.k, S.B.cost z.d (z.b - S.A.action z.a
      (richardson (S.A.action z.a) (S.B.action z.d) z.b z.x z.η i)) ≤ b) :
    (construct S).time z ≤ budget z a b := by
  rw [exactBudget,budget]
  apply Nat.add_le_add_left
  rw [← Finset.card_range z.k, ← smul_eq_mul, ← Finset.sum_const, Finset.card_range]
  apply Finset.sum_le_sum
  intro i hi
  rw [trajectory,work]
  have h := ha i (Finset.mem_range.mp hi)
  have g := hb i (Finset.mem_range.mp hi)
  dsimp only
  omega

end Richardson
end
end RealRAM

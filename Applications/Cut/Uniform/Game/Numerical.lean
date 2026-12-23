import Applications.Cut.Uniform.Solver.RoundedWalk
import Applications.Cut.Uniform.Solver.Schedule
import Applications.Cut.Uniform.Trials.Theory.FreshGrid

/-! State transitions with checked solves. The transition reads the actual
walk weights, scaled capacities and rounded batch. The ideal walk and the
original continuous draw occur solely in its verification. -/
noncomputable section
namespace UniformCut.RAM.Numerical
open MatrixAlgorithms GraphAlgorithms.Elim RealCut CutCertificate Sides Observed Spectral
open Work Classical PricedState
variable {n m k : ℕ} {I L T : Type}
local notation "vs" => List.finRange n
local notation "es" => List.finRange m

structure Board (n m : ℕ) (I L : Type) [DecidableEq I] where
  G : GraphAlgorithms.Graph n m
  edges : ∀ e, G.src e ≠ G.dst e
  hn : 2 ≤ n
  conn : Network.Connected (List.finRange m) G.src G.dst
  t : ℝ
  F : Side ℝ (List.finRange n)
  cert : Clipping.Certificate (List.finRange n) (List.finRange m) G.src G.dst G.weight t F
  is : List I
  test : I → Side ℝ (List.finRange n)
  ls : List L
  owner : L → Fin n → Option I
  layout : SparseTests.Layout (List.finRange n) is test ls owner
  K : ℝ
  lower : 1 ≤ K

variable [DecidableEq I] (b : Board n m I L)

def clipped := Clipping.clip vs es b.t b.G.weight
def testsAt := Persistent.tests vs es b.G.src b.G.dst (clipped b) b.test

def revise (s : State n m I T) (rest : List T) (r : Vec m) : State n m I T :=
  let w := Weights.step b.K s.w (Pricing.score es (testsAt b) (fun e => Pricing.sketch (r e)))
  ⟨w,UniformCut.Adaptive.positive_update es (testsAt b) r b.K s.w b.lower s.positive
    (Persistent.test_laws (graph b.G b.edges) b.conn (Clipping.positive b.cert) b.test).1,
    s.X,rest⟩

def passes (a : Vec m) (v : Vec n) :=
  0 < dot vs v v ∧ form es b.G.src b.G.dst a v v ≤ dot vs v v

/-- Every probe and each right-hand side reached before the first hit
satisfy the shared solve guarantee. -/
def Bounded (a : Vec m) (f : Vec n → Vec n) (p : ℕ) (z : Draw (Fin n)) :=
  let v := WalkCall.power f z.1
  (∀ j, dot vs (z.2 j) (z.2 j) ≤ ((2:ℝ)^(p*13))^2) ∧
  ∀ J, (∀ i, i < J → ¬ passes b a (v (i+1))) → dot vs (v J) (v J) ≤ ((2:ℝ)^(p*13))^2

/-- When a rounded vector passes, the sweep selects a legal nontrivial side.
Consequently the default in `sideOr` is unreachable on successful inputs. -/
def LegalSweep (a c : Vec m) (f : Vec n → Vec n) (p : ℕ) (z : Draw (Fin n)) :=
  let v := WalkCall.power f z.1
  ∀ i, i < 6*p → passes b a (v (i+1)) →
    ∃ Y : Side ℝ vs, Y.val = (SweepScan.choose vs es b.G.src b.G.dst c (factor vs)
      (v (i+1)) (Tape.sortDepth n m)).1

def sideOr (X : Side ℝ vs) (xs : List (Fin n)) : Side ℝ vs :=
  if h : ∃ Y : Side ℝ vs, Y.val = xs then h.choose else X

theorem sideOr_eq (X Y : Side ℝ vs) : sideOr X Y.val = Y := by
  have h : ∃ Z : Side ℝ vs, Z.val = Y.val := ⟨Y,rfl⟩
  rw [sideOr,dite_eq_left h]
  exact Subtype.ext h.choose_spec

def decideTurn (s : State n m I T) (a c : Vec m) (f : Vec n → Vec n) (p : ℕ)
    (z : Draw (Fin n)) : State n m I T :=
  match s.labels with
  | [] => s
  | _ :: rest =>
    let v := WalkCall.power f z.1
    if hit : ∃ i, i < 6*p ∧ passes b a (v (i+1)) then
      let xs := (SweepScan.choose vs es b.G.src b.G.dst c (factor vs) (v (Nat.find hit+1))
        (Tape.sortDepth n m)).1
      {s with X := sideOr s.X xs}
    else
      let sample := fun e i => Sketch.sample b.G.src b.G.dst a c (f (z.2 i)) e
      revise b s rest (fun e => Sweep.middle (Sweep.sorted ((List.range (72*p)).map (sample e))))

def Runs (s : State n m I T) (N : ℕ) (out : Option (Side ℝ vs)) :=
  Trace (graph b.G b.edges) (tests es b.is) (testsAt b) (clipped b) (uniform es)
    b.K (fun _ => True) s.w s.labels s.X N out

def Progress (s next : State n m I T) :=
  ∀ N out, Runs b next N out → Runs b s (N+1) out

theorem transition (s : State n m I T) (p : ℕ) (room : bits n ≤ p)
    (a : Plan (graph b.G b.edges)) (f : Vec n → Vec n) (shares : Fin m ⊕ I → ℝ)
    (call : Persistent.Call vs es b.G.src b.G.dst (tests es b.is) (testsAt b) (clipped b)
      (uniform es) (factor vs) (ell vs) s.w s.X shares a.lam a.load a.x)
    (box : Conditioning.Box vs es a.x a.lam)
    (valid : WalkCall.Branches (edges := b.edges) a p 13 f)
    (z : Draw (Fin n)) (ok : Grid.Safe a p z) :
    Progress b s (decideTurn b s a.x.w a.x.c f p z) ∧
      Bounded b a.x.w f p z ∧ LegalSweep b a.x.w a.x.c f p z := by
  obtain ⟨d,safe,small,rfl⟩ := ok
  have hm : 0 < m := by
    have h := Clipping.edges b.cert
    simp only [count,count_list,List.length_finRange] at h
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (by exact_mod_cast h)
  obtain ⟨probes,steps,hit,miss⟩ := WalkCall.Branches.original (edges := b.edges) a f valid b.hn hm
    (by simpa using b.cert.length_bound) room box d small
  refine ⟨?_,⟨probes,steps⟩,?_⟩
  case refine_2 =>
    intro i hi test
    obtain ⟨Y,eq,_⟩ := hit i hi test
    exact ⟨Y,eq⟩
  intro N out tail
  unfold Runs at *
  cases labels : s.labels with
  | nil =>
    simp only [decideTurn,labels] at tail
    cases tail
    exact .done _ _ _
  | cons l rest =>
    simp only [decideTurn,labels] at tail
    split at tail
    next found =>
      obtain ⟨Y,eq,legal⟩ := hit _ (Nat.find_spec found).1 (Nat.find_spec found).2
      change Y.val = (SweepScan.choose vs es b.G.src b.G.dst a.x.c (factor vs)
        (WalkCall.power f (Grid.rounded m p d).1 (Nat.find found+1)) (Tape.sortDepth n m)).1 at eq
      rw [← eq,sideOr_eq] at tail
      exact .sweep call legal tail
    next no =>
      obtain ⟨u,v,start,steps,tol,js,g⟩ := miss (fun i hi h => no ⟨i,hi,h⟩)
      refine .update (r := WalkCall.estimate (edges := b.edges) a f (List.range (72*p))
        (Grid.rounded m p d).2) call u v (fun _ => ⟨?_,?_⟩) tail
      · intro slow
        exact (safe (.inl ⟨slow,u,_,start,steps,tol⟩)).elim
      · intro e
        rw [js,g]
        exact of_not_not fun h => safe (.inr ⟨e,h⟩)

end UniformCut.RAM.Numerical

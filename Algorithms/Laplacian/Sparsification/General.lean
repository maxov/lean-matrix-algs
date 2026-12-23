import Algorithms.Laplacian.Sparsification.Metered
import Algorithms.Laplacian.Sparsification.Extend
import Algorithms.Laplacian.Sparsification.Project

/-! A single program handles isolated vertices and arbitrary positive
support. If sampling would not save edges we return the input.
Otherwise the connected solver runs at half the requested tolerance. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Machine.General
open MatrixAlgorithms RAMLib RAMLib.Online RAMLib.Online.Flat
open Cslib.GenericRAM.Algebraic GraphAlgorithms.Elim GraphAlgorithms.Elim.Accelerated
open Resistance Augmentation
variable {n m k K Y w r q : ℕ} {G : Graph n m} {ε W : ℝ}

def Result (G : Graph n m) (k w : ℕ) (ε : ℝ) (x : Exit r) :=
  ∃ (p : ℕ) (B : Graph n k), x.1 = .inl p ∧ p < 2^w ∧ p + COO.width k ≤ 2^w ∧
    Cslib.GenericRAM.OutputsSlice x.2.mem p (Edges.graphEnc.encode ⟨n,k,B⟩) ∧
    Supported G B ∧ G.Sparsifies B k ε

private abbrev call := Registers.rename (M := real) (Registers.initial (by decide : 24 ≤ 32))

variable (d : Dimensions)

def expanded : Dimensions := ⟨d.n+1,d.m+d.n,d.K,2*d.Y⟩

def positive : Flat.Block 32 :=
  .seq (.cpu (call (extend d.n d.m d.Y))) <|
  .seq (expanded d).body (.cpu (call projection))

def setup : BatchCode :=
  .seq (.op (.const 21 (.word 0))) <| .seq (.op (.const 2 (.word d.m)))
    (.op (.const 3 (.word (expanded d).requested)))

def program : Flat.Block 32 :=
  .seq (.cpu (setup d)) (.branch (Algebraic.belowLength 3 2) (positive d) (.cpu .skip))

theorem program_size : (program d).size = 5 + (extend 0 0 0).size + projection.size + (expanded d).body.size := by
  simp only [program,positive,Flat.Block.size,call,Registers.size]
  have same : (extend d.n d.m d.Y).size = (extend 0 0 0).size := rfl
  rw [same]
  change 3+(0+(_+(_+_))+2) = _
  omega

def last := bound (expanded d).scores (expanded d).m (expanded d).requested +
  COO.width (expanded d).requested

def outputCount := min d.m (expanded d).requested

def fuel (W : ℝ) :=
  if (expanded d).requested < d.m then
    4 + (extendTime d.n d.m + ((expanded d).fuel W + (31*(expanded d).requested+32)))
  else 6

structure Space (w : ℕ) : Prop where
  fit : (program d).size < 2^w
  wide : factor d.n d.m d.Y < 2^w
  room : start d.m + COO.width (d.m+d.n) < 2^w
  inner : (expanded d).Space w
  limit : last d < 2^w

open RAMLib.Parameters (Metered)

def bits (d : Dimensions) :=
  if (expanded d).requested < d.m then (expanded d).coins else 0

theorem metered : Metered Dimensions.bank Space program bits := by
  obtain ⟨hn,hm,hk,hy⟩ := Dimensions.args
  have middle := Dimensions.metered (f := expanded) (R := Space)
    (hn.add (.const 1)) (hm.add hn) hk ((Parameters.Word.const 2).mul hy)
    (fun _ _ space => space.inner)
  have pos : Metered Dimensions.bank Space positive (fun x => (expanded x).coins) :=
    ((Metered.cpu (.rename (Registers.initial (by decide : 24 ≤ 32)) extend_template)).seq
      (middle.seq (.cpu (.fixed (Registers.rename (Registers.initial (by decide : 24 ≤ 32))
        projection))))).congr (fun _ => Nat.zero_add _)
  have count := draws_word (hn.add (.const 1)) (hm.add hn) hk ((Parameters.Word.const 2).mul hy)
  have init : Parameters.Template Dimensions.bank setup :=
    .seq (.op _) (.seq (.word _ hm) (.word _ count))
  refine (Metered.gated (Algebraic.belowLength 3 2)
    (fun d => decide ((expanded d).requested < d.m)) init ?_ pos).congr
      (fun d => by simp only [bits,decide_eq_true_eq])
  intro d w space s
  have cap := space.room
  have end' := space.limit
  unfold Augmentation.start COO.width COO.height COO.weights COO.columns at cap
  unfold last COO.width COO.height COO.weights COO.columns at end'
  have fm : d.m < 2^w := by omega
  have fc : (expanded d).requested < 2^w := by omega
  let z := ((s.set 21 (.inl 0)).set 2 (.inl d.m)).set 3 (.inl (expanded d).requested)
  exact ⟨z,3,(Algebraic.exec_word (Nat.two_pow_pos _)).seq
    ((Algebraic.exec_word fm).seq (Algebraic.exec_word fc)),Algebraic.wordLt_eval fc fm rfl rfl⟩

private theorem project_call {s : BatchState} {B : Graph (n+1) k}
    (hn : 0 < n) (fit : n+1 < 2^w) (he : 0 < ε) (small : ε ≤ 1) (inv : 1/ε ≤ Y)
    (src : Sampled (augment G Y) B) (ok : (augment G Y).Sparsifies B k (ε/2))
    (out : Algebraic.slice 21 Edges.graphEnc w ⟨n+1,k,B⟩ s) (addr : s.regs 21 = .inl q)
    (room : q+COO.width k+COO.width k < 2^w) :
    ∃ t, Cslib.GenericRAM.Exec w (call projection) s t (31*k+32) ∧
      Result G k w ε (t.regs 21,t) := by
  obtain ⟨p,nn,x,rfl⟩ := src
  obtain ⟨a,ptr,hp,hi,cells,valid⟩ := out
  obtain ⟨u,go,⟨z,pos,hz,end',data,_⟩,_,_⟩ := projection_spec (s := low s)
    (H := sample (augment G Y) p nn x) hn fit ⟨a,ptr,hp,hi,cells,valid⟩ addr room
  obtain ⟨t,run,eq,_⟩ := Registers.invoke (x := s) (by decide : 24 ≤ 32) go
  subst u
  rw [graph_length] at end'
  exact ⟨t,run,z,_,pos,hz,end',data,sample_supported G hn Y p nn x,
    project_sample hn he small inv ok⟩

private theorem unchanged {s : BatchState} (he : 0 < ε)
    (src : Cslib.GenericRAM.OutputsSlice s.mem 0 (Edges.graphEnc.encode ⟨n,m,G⟩))
    (ptr : s.regs 21 = .inl 0) (cap : COO.width m < 2^w) :
    Result G m w ε (s.regs 21,s) := by
  exact ⟨0,G,ptr,Nat.two_pow_pos _,by omega,src,fun i hi => ⟨i,hi,rfl,rfl⟩,
    G.sparsifies_of_exact (fun _ => rfl) le_rfl he.le⟩

private theorem positive_spec {pc H : ℕ} {prog : Flat.Program 32} {v : Score (Exit 32)}
    {s : BatchState} (G : Graph d.n d.m) (space : Space d w)
    (hn : 0 < d.n) (hk : 0 < d.K) (hy : 0 < d.Y)
    (he : 0 < ε) (small : ε ≤ 1) (inv : 1/ε ≤ d.Y)
    (ratio : ∀ e, (augment G d.Y).weight e ≤ W * (augment G d.Y).unitWeight)
    {two : 2^1 < 2^w}
    (placed : Placed (Source.coin w two) prog pc (positive d)) (timed : v.deadline = true)
    (cells : Cslib.GenericRAM.OutputsSlice s.mem 0 (Edges.graphEnc.encode ⟨d.n,d.m,G⟩))
    (done : ∀ t, Result G (expanded d).requested w ε (t.regs 21,t) →
      Bound (step (Source.coin w two) prog) v (pc+(positive d).size,t) H 1 0) :
    Bound (step (Source.coin w two) prog) v (pc,s) H
      (extendTime d.n d.m + ((expanded d).fuel W + (31*(expanded d).requested+32))) (7/d.K) := by
  let a := expanded d
  obtain ⟨u,go,input⟩ := extend_spec (s := low s) (G := G) cells hy space.wide space.room
  obtain ⟨x,run,eq,_⟩ := Registers.invoke (x := s) (by decide : 24 ≤ 32) go
  subst u
  have accuracy : 1/(ε/2) ≤ ((expanded d).Y:ℝ) := by
    change 1/(ε/2) ≤ ((2*d.Y:ℕ):ℝ)
    push_cast
    rw [show 1/(ε/2) = 2*(1/ε) by ring]
    exact mul_le_mul_of_nonneg_left inv (by norm_num)
  have solve := a.body_spec (H := H) (T := 31*a.requested+32+1) (v := v) (s := x)
    (augment G d.Y) space.inner (connected G hy) (Nat.succ_lt_succ hn) hk
    (by positivity : 0 < ε/2) (by linarith) accuracy ratio placed.right.left timed input (by
      intro y B sampled good out addr
      obtain ⟨z,write,result⟩ := project_call hn space.inner.small.2.1 he small inv
        sampled good out addr space.limit
      refine (Bound.cpu placed.right.right write.within ?_).deadline timed
      simpa only [positive,Flat.Block.size,Nat.add_assoc] using! done z result)
  have proof := (Bound.cpu placed.left run.within solve).deadline timed
  apply proof.mono le_rfl _ le_rfl
  unfold Dimensions.fuel a
  omega

theorem reference (G : Graph d.n d.m) (space : Space d w)
    (hk : 0 < d.K) (hy : 0 < d.Y) (he : 0 < ε) (small : ε ≤ 1)
    (inv : (expanded d).requested < d.m → 1/ε ≤ d.Y)
    (ratio : 0 < d.n → ∀ e, (augment G d.Y).weight e ≤ W * (augment G d.Y).unitWeight)
    (two : 2^1 < 2^w) :
    (Trial.check (program d) 21 (Result G (outputCount d) w ε) 0).risk
      (Source.coin w two) (fuel d W) (0,initialState 32 (request G d.K d.Y)) ≤ 7/d.K := by
  let S := Source.coin w two
  let P := Result G (outputCount d) w ε (r := 32)
  let J := Trial.check (program d) 21 P 0
  let H := fuel d W
  let s := initialState 32 (request G d.K d.Y)
  let z := ((s.set 21 (.inl 0)).set 2 (.inl d.m)).set 3 (.inl (expanded d).requested)
  have placed : Placed S J.code 0 (program d) := Placed.top _ _ space.fit
  have hm : d.m < 2^w := by
    have cap := space.room
    unfold Augmentation.start COO.width COO.height COO.weights COO.columns at cap
    omega
  have hc : (expanded d).requested < 2^w := by
    have cap := space.limit
    unfold last COO.width COO.height COO.weights COO.columns at cap
    omega
  have init : Cslib.GenericRAM.Exec w (setup d) s z 3 :=
    (Algebraic.exec_word (Nat.two_pow_pos _)).seq ((Algebraic.exec_word hm).seq (Algebraic.exec_word hc))
  have test := Algebraic.wordLt_eval (s := z) (idx := 3) (len := 2) hc hm rfl rfl
  obtain ⟨cells,_⟩ := MatrixAlgorithms.split (l := Edges.graphEnc.encode ⟨d.n,d.m,G⟩)
    (r := [.inl d.K,.inl d.Y]) (initial_slice (request G d.K d.Y))
  have stop (t : BatchState) (ok : P (t.regs 21,t)) :
      Bound (step S J.code) J.score ((program d).size,t) H 1 0 := by
    have move : real.validMove S.width (t.regs 21) = true := by
      obtain ⟨p,_,ptr,hp,_⟩ := ok
      change t.regs 21 = .inl p at ptr
      rw [ptr]
      exact decide_eq_true hp
    exact Trial.success (s := S) (a := program d) (out := 21) (x := t)
      (P := P) space.fit move ok le_rfl

  by_cases useful : (expanded d).requested < d.m
  · have hn : 0 < d.n := (G.src ⟨0,Nat.zero_lt_of_lt useful⟩).isLt |> Nat.zero_lt_of_lt
    have inner := positive_spec d (v := J.score) (H := H) (s := z) G space hn hk hy he small (inv useful)
      (ratio hn) placed.right.yes rfl cells (by
        intro t good
        have eq : 0+(Flat.Block.cpu (setup d)).size+(Flat.Block.cpu (.skip : BatchCode)).size+2+
            (positive d).size = (program d).size := by
          simp only [program,Flat.Block.size]
          omega
        rw [eq]
        apply stop t
        simpa only [P,outputCount,min_eq_right useful.le] using good)
    have enter := (Bound.next (placed.right.take (test.trans (by simp [useful]))) inner).deadline rfl
    have run := (Bound.cpu placed.left init.within enter).deadline rfl
    exact run.le H le_rfl (fun _ => by simp only [H,fuel,ite_eq_left useful]; omega)
  have cap := space.room
  unfold Augmentation.start at cap
  have ok : P (z.regs 21,z) := by
    unfold P outputCount
    rw [min_eq_left (le_of_not_gt useful)]
    exact unchanged (G := G) (s := z) he cells rfl (by omega)
  have jump := (Bound.next (placed.right.past (x := z)) (by
    simpa only [program,Flat.Block.size,Nat.add_assoc,zero_add] using! stop z ok)).deadline rfl
  have enter := (Bound.next (placed.right.skip (test.trans (by simp [useful]))) jump).deadline rfl
  have run := (Bound.cpu placed.left init.within enter).deadline rfl
  exact (run.le H le_rfl (fun _ => by simp only [H,fuel,ite_eq_right useful]; omega)).trans (by positivity)

end GraphAlgorithms.Graph.Sparsification.Machine.General

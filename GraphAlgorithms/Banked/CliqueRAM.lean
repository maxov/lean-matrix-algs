import GraphAlgorithms.SampledPivot
import GraphAlgorithms.Banked.QuantileRAM

/-! Compose the inverse-CDF program with an edge-emission pass. The two
tape blocks have exactly the size of the star. The caller retains the
star, including its original endpoint labels. -/
namespace GraphAlgorithms.Elim.RAM
open RealRAM
noncomputable section
open Quantile
variable {N : ℕ}

structure Star (N : ℕ) where
  input : Input
  ends : Fin input.n → Fin N

def Source (N : ℕ) : Layout (Star N) where
  holds a s := inputs.holds a.input s ∧ ∀ i : Fin a.input.n, s.nat 9 i = (a.ends i).val
  total a := by
    obtain ⟨s,h⟩ := inputs.total a.input
    exact ⟨⟨fun b => if b = 9 then pad (fun i => (a.ends i).val) else s.nat b,s.scalar⟩,
      ⟨h.1,h.2⟩,pad_val (fun i => (a.ends i).val)⟩
  unique := by
    rintro ⟨a,x⟩ ⟨b,y⟩ s ⟨ha,hx⟩ ⟨hb,hy⟩
    have eq : a = b := inputs.unique _ _ _ ha hb
    subst b
    rw [show x = y from funext fun i => Fin.ext ((hx i).symm.trans (hy i))]

def Prepared (N : ℕ) : Layout (Star N) where
  holds a s := (Source N).holds a s ∧ outputs.holds (answer a.input) s
  total a := by
    obtain ⟨s,⟨h,k⟩⟩ := (Source N).total a
    obtain ⟨t,_,p⟩ := outputs.total (answer a.input)
    exact ⟨⟨fun b => if b = 14 ∨ b = 15 then t.nat b else s.nat b,s.scalar⟩,
      ⟨⟨h.1,h.2⟩,k⟩,h.1,fun i => ⟨(p i).1,(p i).2⟩⟩
  unique _ _ s h k := (Source N).unique _ _ s h.1 k.1

structure Block (N : ℕ) where
  n : ℕ
  data : Fin n → Edge N

def Cell (s : Memory) (i : ℕ) (e : Edge N) :=
  s.nat 16 i = e.a.val ∧ s.nat 17 i = e.b.val ∧ s.scalar 16 i = e.w

def Target (N : ℕ) : Layout (Block N) where
  holds B s := s.nat 8 0 = B.n ∧ ∀ i : Fin B.n, Cell s i (B.data i)
  total B := by
    refine ⟨⟨fun b => if b = 8 then fun _ => B.n else if b = 16 then
      pad (fun i => (B.data i).a.val) else pad (fun i => (B.data i).b.val),
      fun _ => pad (fun i => (B.data i).w)⟩,rfl,fun i => ?_⟩
    simp [Cell]
  unique := by
    rintro ⟨n,f⟩ ⟨m,g⟩ s ⟨hn,hf⟩ ⟨hm,hg⟩
    have eq : n = m := hn.symm.trans hm
    subst m
    have same (i) : f i = g i := by
      obtain ⟨ha,hb,hw⟩ := hf i
      obtain ⟨ha',hb',hw'⟩ := hg i
      exact Edge.mk.injEq .. |>.mpr ⟨Fin.ext (ha.symm.trans ha'),Fin.ext (hb.symm.trans hb'),
        hw.symm.trans hw'⟩
    rw [funext same]

def choose (a : Star N) (p : Pair a.input.n) : Edge N :=
  ⟨a.ends p.1,a.ends p.2,a.input.w p.1 * a.input.w p.2 / (a.input.w p.1 + a.input.w p.2),
   div_pos (mul_pos (a.input.pos _) (a.input.pos _)) (add_pos (a.input.pos _) (a.input.pos _))⟩

def result (a : Star N) : Block N := ⟨a.input.n,fun i => choose a (a.input.pairs i)⟩
def index (b : ℕ) : NatExpr 1 true := .load b idx
def w (b : ℕ) : ScalarExpr 1 true := .load 9 (index b)
def writeEdge : Extended 1 :=
  .storeNat 16 idx (.load 9 (index 14)) ;;
  .storeNat 17 idx (.load 9 (index 15)) ;;
  .store 16 idx (.div (.mul (w 14) (w 15)) (.add (w 14) (w 15)))
def emit := Code.forRange count writeEdge

def setup (N : ℕ) : Algorithm (Source N) (Prepared N) (GraphOf id)
    (fun a => time a.input.n) Quantile.program.writes true where
  program := Quantile.program
  correct := by
    intro a s hs
    let t := (RealRAM.run Quantile.program emptyEnv s).value
    have f : Frame Quantile.program.writes s t := Code.frame _ _ _
    have eq (b : ℕ) (h : b = 8 ∨ b = 9) : t.nat b = s.nat b :=
      f.nat b (by rcases h with rfl|rfl <;> simp [program,phase,scan,scanBody,body,search,
        bisect,bank,Code.writes,Region.union,scalarBank])
    have sc (b : ℕ) (h : b ≠ 12) : t.scalar b = s.scalar b :=
      f.scalar b (by simp [program,phase,scan,scanBody,body,search,bisect,Code.writes,
        Region.union,scalarBank,h])
    obtain ⟨o,tm,_⟩ := measured _ s hs.1
    refine ⟨⟨f,a,rfl,⟨?_,?_⟩,o⟩,tm⟩
    · change inputs.holds a.input t
      exact ⟨by rw [eq 8 (.inl rfl),hs.1.1], by rw [eq 8 (.inl rfl),hs.1.2.1],
        fun i => by rw [sc 9 (by decide),hs.1.2.2.1 i],
        fun i => by rw [sc 10 (by decide),hs.1.2.2.2.1 i],
        fun i => by rw [sc 11 (by decide),hs.1.2.2.2.2 i]⟩
    exact fun i => (congrFun (eq 9 (.inr rfl)) i).trans (hs.2 i)

theorem emit_spec (a : Star N) (s : Memory) (h : (Prepared N).holds a s) :
    let r := RealRAM.run emit emptyEnv s
    (Target N).holds (result a) r.value ∧ r.usage.steps ≤ 3 + a.input.n * 29 ∧
      r.usage.peakNat ≤ max N (peak a.input.n) := by
  let I (i : ℕ) (t : Memory) := Frame writeEdge.writes s t ∧
    ∀ j : Fin a.input.n, j.val < i → Cell t j (choose a (a.input.pairs j))
  let M := max N (peak a.input.n)
  have init : count.read emptyEnv s = a.input.n ∧ count.peak emptyEnv s ≤ M ∧ I 0 s := by
    refine ⟨h.1.1.1,?_,Frame.refl _ _,fun _ h => by omega⟩
    change max 0 (max 8 (s.nat 8 0)) ≤ _
    rw [h.1.1.1]; unfold M peak; omega
  have step (i : ℕ) (hi : i < a.input.n) (t : Memory) (ht : I i t) :
      let r := RealRAM.run writeEdge (push i emptyEnv) t
      I (i+1) r.value ∧ r.usage.steps ≤ 27 ∧ r.usage.peakNat ≤ M := by
    let j : Fin a.input.n := ⟨i,hi⟩
    let p := a.input.pairs j
    have get (b : ℕ) (h₁ : b ≠ 16) (h₂ : b ≠ 17) : t.nat b = s.nat b :=
      ht.1.nat b (by simp [writeEdge,Code.writes,Region.union,scalarBank,h₁,h₂])
    have x : t.nat 14 i = p.1.val := (congrFun (get 14 (by decide) (by decide)) i).trans (h.2.2 j).1
    have y : t.nat 15 i = p.2.val := (congrFun (get 15 (by decide) (by decide)) i).trans (h.2.2 j).2
    have ends (l : Fin a.input.n) : t.nat 9 l = (a.ends l).val :=
      (congrFun (get 9 (by decide) (by decide)) l).trans (h.1.2 l)
    have W : Holds 9 a.input.w t := fun l => by
      rw [ht.1.scalar 9 (by simp [writeEdge,Code.writes,Region.union,scalarBank]),h.1.1.2.2.1 l]
    let e := choose a p
    have val : (RealRAM.run writeEdge (push i emptyEnv) t).value =
        ((t.writeNat 16 i e.a).writeNat 17 i e.b).write 16 i e.w := by
      simp [writeEdge,index,idx,w,Code.run,NatExpr.eval,ScalarExpr.eval,NatExpr.read,
        ScalarExpr.read,push,Memory.writeNat,Memory.write,x,y,ends,W p.1,W p.2,e,choose]
    refine ⟨⟨ht.1.trans (writeEdge.frame _ _),?_⟩,le_rfl,?_⟩
    · rw [val]
      intro l hl
      by_cases eq : l.val = i
      · rw [show l = j from Fin.ext eq]
        simp [Cell,Memory.writeNat,Memory.write,e,p,j]
      obtain ⟨u,v,z⟩ := ht.2 l (by omega)
      simp [Cell,Memory.writeNat,Memory.write,eq,u,v,z]
    · have := (a.ends p.1).isLt
      have := (a.ends p.2).isLt
      have := p.1.isLt
      have := p.2.isLt
      simp [writeEdge,index,idx,w,Code.run,NatExpr.eval,ScalarExpr.eval,Usage.append,
        ScalarExpr.peak,NatExpr.peak,NatExpr.read,push,Memory.writeNat,x,y,ends,M,peak]
      omega
  obtain ⟨⟨fr,out⟩,tm,pk⟩ := Triple.measuredLoop writeEdge emptyEnv s count a.input.n
    27 M I init step
  exact ⟨⟨(congrFun (fr.nat 8 (by simp [writeEdge,Code.writes,Region.union,scalarBank])) 0).trans
    h.1.1.1,fun i => out i i.isLt⟩,tm,pk⟩

def emission (N : ℕ) : Algorithm (Prepared N) (Target N) (GraphOf result)
    (fun a => 3 + a.input.n * 29) emit.writes true :=
  .ofHoare emit (fun a s hs => ⟨(emit_spec a s hs).1,(emit_spec a s hs).2.1⟩)

def program := Quantile.program ;; emit

def algorithm (N : ℕ) : Algorithm (Source N) (Target N) (GraphOf result)
    (fun a => batchCost a.input.n) program.writes true :=
  ((emission N).comp (setup N)).mono (fun a => by
    change time a.input.n + (3+a.input.n*29) ≤ batchCost a.input.n
    exact le_of_eq (by unfold batchCost time height; ring))

theorem measured_batch (a : Star N) (s : Memory) (hs : (Source N).holds a s) :
    let r := RealRAM.run program emptyEnv s
    (Target N).holds (result a) r.value ∧ r.usage.steps ≤ batchCost a.input.n ∧
      r.usage.peakNat ≤ max N (peak a.input.n) := by
  obtain ⟨⟨_,y,eq,h⟩,_⟩ := (setup N).correct a s hs
  change y = a at eq
  subst y
  obtain ⟨out,_,pk⟩ := emit_spec _ _ h
  exact ⟨out,((algorithm N).correct a s hs).2,
    max_le ((measured _ _ hs.1).2.2.trans (le_max_right _ _)) pk⟩

theorem near_linear (N : ℕ) (L : Filter (Star N)) :
    ComputableInO (Source N) (Target N) (GraphOf result) L
      (fun a => 1 + a.input.n * (1 + height a.input.n)) true := by
  apply (algorithm N).computable.bigO L _ 87
  intro a
  unfold batchCost height
  nlinarith

end
end GraphAlgorithms.Elim.RAM

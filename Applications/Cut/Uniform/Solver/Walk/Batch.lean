import Applications.Cut.Uniform.Solver.Walk.Sample

/-! All probes share a fixed solve function. The loop maintains the
completed columns of the sample matrix and the entire unread input. -/
noncomputable section
namespace UniformCut.RAM.Walk
open MatrixAlgorithms Kernel GraphAlgorithms GraphAlgorithms.Elim
open RAMLib RAMLib.Algebraic RAMLib.Registers RAMLib.Online.Flat Cslib.GenericRAM
open Cslib.GenericRAM.Algebraic
variable {n m k p w v q r c a d l g u L : ℕ} {G : GraphAlgorithms.Graph n m}
    {s : RAMLib.Online.Flat.Data 25} {words : Pool n m k} {cap : Vec m} {z : ℕ → Vec n}

def probeLoop (r c a q d l g u n m k p L : ℕ) : CPU 25 :=
  .seq (.seq (.op (.const 23 (.word 0))) (.op (.const 24 (.word L)))) <|
  .loop (belowLength 23 24) <| .seq (probe r c a q d l g u n m k p L)
    (.seq (.op (.const 1 (.word 1))) (.op (.alu .wordAdd 23 ![23,1])))

def batchTime (n m k p L : ℕ) := 2+(L*(probeTime n m k p+2+2)+2)

theorem probeLoop_spec (h : Fixed G words r c a q d p w v s)
    (safe : l+m ≤ d) (cost : Holds (view regs s) l cap)
    (read : g+L*n ≤ d) (below : d+n+n+25+2^w ≤ u) (fit : u+L < 2^v) (room : u+m*L < 2^v)
    (data : ∀ j, j < L → Holds (view regs s) (g+j*n) (z j))
    (norm : ∀ j, Spectral.dot (List.finRange n) (z j) (z j) ≤ ((2:ℝ)^(p*13))^2) :
    let f := Numerical.resolve G p w (tickets G words)
    let A : Dense.Mat m L := Matrix.of fun e j => Sketch.sample G.src G.dst G.weight cap (f (z j.val)) e
    ∃ t, ExecWithin v (probeLoop r c a q d l g u n m k p L) s t (batchTime n m k p L) ∧
      Holds (view regs t) u (Dense.flat A) ∧ (∀ j, j < d+n → t.mem j = s.mem j) ∧
      ∀ j, RateLoop.persistent j → t.regs j = s.regs j := by
  intro f A
  let sample (e : Fin m) (j : ℕ) := Sketch.sample G.src G.dst G.weight cap (f (z j)) e
  let I (j : ℕ) (t : RAMLib.Online.Flat.Data 25) :=
    t.regs 23 = .inl j ∧ t.regs 24 = .inl L ∧
    (∀ (e : Fin m) i, i < j → t.mem (u+e.val*L+i) = .inr (sample e i)) ∧
    (∀ i, i < d+n → t.mem i = s.mem i) ∧ ∀ i, RateLoop.persistent i → t.regs i = s.regs i
  have size : L < 2^v := by omega
  have one : 1 < 2^v := by have := Nat.two_pow_pos w; omega
  let y := (s.set 23 (.inl 0)).set 24 (.inl L)
  have init : I 0 y := ⟨rfl,rfl,by simp,fun _ _ => rfl,by rintro _ (rfl|rfl|rfl|rfl|rfl) <;> rfl⟩
  obtain ⟨t,go,_,_,out,fr,save⟩ := scan
    (body := .seq (probe r c a q d l g u n m k p L)
      (.seq (.op (.const 1 (.word 1))) (.op (.alu .wordAdd 23 ![23,1]))))
    (b := probeTime n m k p+2) 23 24 size I (fun _ _ h => ⟨h.1,h.2.1⟩) init (by
      rintro j t ⟨cur,lim,prev,fr,keep⟩ lt
      have low := Nat.mul_le_mul_right n lt
      rw [Nat.succ_mul] at low
      obtain ⟨b,run,col,same,regs⟩ := probe_spec (g := g) (cap := cap) (h.keep (t := t) fr)
        safe (fun i => (fr (l+i.val) (by omega)).trans (cost i)) cur lt (by omega)
        below fit room (fun i => (fr (g+j*n+i.val) (by omega)).trans (data j lt i)) (norm j)
      have idx := (regs 23 (.inr (.inl rfl))).trans cur
      have next := exec_wordAdd (x := b.set 1 (.inl 1)) (a := 23) (b := 1) (dst := 23)
        (u := j) (v := 1) idx rfl (by omega : j+1 < 2^v)
      refine ⟨_,run.seq ((exec_word one).seq next).within,rfl,(regs 24 (.inr (.inr rfl))).trans lim,
        ?_,fun i hi => (same i (.inl hi)).trans (fr i hi),?_⟩
      · intro e i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with earlier|rfl
        · apply (same (u+e.val*L+i) (.inr ⟨by omega,?_⟩)).trans (prev e i earlier)
          intro a
          rcases le_or_gt e.val a.val with le|gt
          · have := Nat.mul_le_mul_right L le
            omega
          have gap := Nat.mul_le_mul_right L gt
          rw [Nat.succ_mul] at gap
          omega
        exact col e
      intro i hi
      have eq := (regs i (.inl hi)).trans (keep i hi)
      rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact eq)
  refine ⟨t,((exec_word (Nat.two_pow_pos v)).seq (exec_word size)).within.seq go,?_,fr,save⟩
  intro i
  obtain ⟨⟨e,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [Dense.flat_apply]
  change t.mem (u+(j.val+L*e.val)) = _
  rw [Nat.mul_comm L,show u+(j.val+e.val*L) = u+e.val*L+j.val by omega]
  exact out e j.val j.isLt

end UniformCut.RAM.Walk

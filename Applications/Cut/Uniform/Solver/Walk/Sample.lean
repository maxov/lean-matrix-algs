import Applications.Cut.Uniform.Solver.Walk.Step
import Algorithms.Graph.Incidence.WeightedAt
import Algorithms.Matrix.Vector.ZipAt
import Algorithms.Matrix.RowMajor.Transfer

/-! One column of the sketch. Read a row from the probe batch, solve,
then reuse the solver scratch for the edge currents and magnitudes. -/
noncomputable section
namespace UniformCut.RAM.Walk
open MatrixAlgorithms Kernel GraphAlgorithms GraphAlgorithms.Elim GraphAlgorithms.Elim.Incidence
open RAMLib RAMLib.Registers RAMLib.Online.Flat CutCertificate Cslib.GenericRAM
variable {n m k p w v q r c a d l j g u L : ℕ} {G : GraphAlgorithms.Graph n m} {b : Vec n}
    {s : RAMLib.Online.Flat.Data 25} {words : Pool n m k} {cap : Vec m}

def sampleAt (r c a l d n m : ℕ) : CPU 25 :=
  .seq (rename regs (Edges.weightedAt .minus m r c a (d+n) (d+n+n)))
    (rename regs (zipAt m (d+n+n) l (d+n+n) (absoluteRatio (1/2))))

theorem sampleAt_spec (h : Fixed G words r c a q d p w v s)
    (safe : l+m ≤ d) (cost : Holds (view regs s) l cap)
    (vec : Holds (view regs s) (d+n) b) :
    ∃ t, ExecWithin v (sampleAt r c a l d n m) s t (35*m+18) ∧
      Holds (view regs t) (d+n+n) (Sketch.sample G.src G.dst G.weight cap b) ∧
      (∀ i, i < d+n+n ∨ d+n+n+m ≤ i → t.mem i = s.mem i) ∧
      ∀ i, kept i → t.regs i = s.regs i := by
  have space := h.room
  have lim := Machine.Stream.front_fits (Machine.systemInput G 1 b (Conditioning.solverBits p 13)) h.hn h.hw
  change Machine.Stream.frontSize n m < 2^w at lim
  unfold Machine.Stream.frontSize COO.width COO.height COO.weights at lim
  have fit : d+n+n+m < 2^v := by omega
  have one : 1 < 2^v := by omega
  obtain ⟨x,first,out,fr⟩ := Edges.weightedAt_spec (G := G) (p := d+n+n) .minus
    h.rows h.cols h.weights vec (h.hr.trans (by omega)) (h.hc.trans (by omega))
    (h.ha.trans (by omega)) le_rfl one fit
  let z := merge regs s x
  obtain ⟨y,last,val,rest⟩ := zipAt_spec (s := view regs z) (y := cap) (q := l)
    (absoluteRatio_spec (1/2)) out (fun i => (fr (l+i.val) (by omega)).trans (cost i))
    one fit (by omega) fit (.inr le_rfl) (.inl (by omega))
  have run := (Registers.exec regs (x := s) first).within.seq (Registers.exec regs (x := z) last).within
  refine ⟨_,run.mono (by omega),?_,fun i hi => (rest i hi).trans (fr i hi),?_⟩
  · intro i
    apply (val i).trans
    simp only [Sketch.sample,Sketch.signed,mag_eq_abs,Edges.Sign.apply]
    congr 2
    push_cast
    rw [div_eq_mul_inv (1/2 * _) _,mul_inv_rev]
    ring
  intro i hi
  exact Frame.saved run i (by rcases hi with (rfl|rfl|rfl|rfl|rfl)|rfl|rfl <;> rfl)

def rowRegs : Fin 9 ↪ Fin 25 :=
  (Registers.initial (by decide : 9 ≤ 25)).trans
    ((Equiv.swap 3 20).trans (Equiv.swap 8 23)).toEmbedding

theorem offRow : ∀ i, RateLoop.persistent i ∨ i = 24 → ∀ j, rowRegs j ≠ i := by
  unfold RateLoop.persistent
  decide

def probe (r c a q d l g u n m k p L : ℕ) : CPU 25 :=
  .seq (rename rowRegs (Dense.readRow g (d+n) n)) <|
  .seq (solveInto r c a q d n m k p) <|
  .seq (sampleAt r c a l d n m) (rename rowRegs (Dense.writeColumn (d+n+n) u m L))

def probeTime (n m k p : ℕ) := 7*n+9+(solveIntoTime n m k p+(35*m+18+(8*m+9)))

theorem probe_spec (h : Fixed G words r c a q d p w v s)
    (safe : l+m ≤ d) (cost : Holds (view regs s) l cap)
    (idx : s.regs 23 = .inl j) (col : j < L) (read : g+j*n+n ≤ d)
    (below : d+n+n+25+2^w ≤ u) (fit : u+L < 2^v) (room : u+m*L < 2^v)
    (data : Holds (view regs s) (g+j*n) b)
    (norm : Spectral.dot (List.finRange n) b b ≤ ((2:ℝ)^(p*13))^2) :
    let x := Numerical.resolve G p w (tickets G words) b
    let z := Sketch.sample G.src G.dst G.weight cap x
    ∃ t, ExecWithin v (probe r c a q d l g u n m k p L) s t (probeTime n m k p) ∧
      (∀ i, t.mem (u+i.val*L+j) = .inr (z i)) ∧
      (∀ i, i < d+n ∨ u ≤ i ∧ (∀ e : Fin m, i ≠ u+e.val*L+j) → t.mem i = s.mem i) ∧
      ∀ i, kept i → t.regs i = s.regs i := by
  intro x z
  have pos := Nat.two_pow_pos w
  have one : 1 < 2^v := by omega
  obtain ⟨t,start,out,key,fr⟩ := Dense.readRow_spec (s := view rowRegs s) (x := b)
    (n := n) (p := d+n) (q := g) (j := j) idx one (by omega) (by omega) (by omega) data
  let y := merge rowRegs s t
  have hy := h.keep (t := y) (fun i hi => fr i (.inl hi))
  obtain ⟨o,solve,vec,same,save⟩ := solveInto_spec (b := b) hy out norm
  obtain ⟨e,pass,val,rest,keep⟩ := sampleAt_spec
    (hy.keep (t := o) (fun i hi => same i (.inl hi))) safe (cap := cap)
    (fun i => (same (l+i.val) (by omega)).trans ((fr _ (by omega)).trans (cost i))) vec
  have seq : e.regs 23 = .inl j := (keep 23 (.inr (.inl rfl))).trans
    ((save 23 (.inr (.inl rfl))).trans ((Registers.read rowRegs s t 8).trans key))
  have lim : d+n+n+m ≤ u := by
    have sz := Machine.Stream.front_fits (Machine.systemInput G 1 b (Conditioning.solverBits p 13)) h.hn h.hw
    change Machine.Stream.frontSize n m < 2^w at sz
    unfold Machine.Stream.frontSize COO.width COO.height COO.weights at sz
    omega
  obtain ⟨f,put,ans,last,old⟩ := Dense.writeColumn_spec (s := view rowRegs e) (x := z)
    (q := d+n+n) (j := j) seq col one fit room lim val
  refine ⟨_,(Registers.exec rowRegs (x := s) start).within.seq (solve.seq
    (pass.seq (Registers.exec rowRegs (x := e) put).within)),ans,?_,?_⟩
  · intro i hi
    have miss : ∀ a : Fin m, i ≠ u+a.val*L+j := by
      rcases hi with lo|lo
      · intro a
        omega
      exact lo.2
    exact (old i miss).trans ((rest i (by omega)).trans ((same i (by omega)).trans (fr i (by omega))))
  intro i hi
  by_cases eq : i = 23
  · subst i
    exact ((Registers.read rowRegs e f 8).trans last).trans idx.symm
  have other : RateLoop.persistent i ∨ i = 24 := by unfold kept at hi; tauto
  exact (Registers.other rowRegs e f i (offRow i other)).trans
    ((keep i hi).trans ((save i hi).trans (Registers.other rowRegs s t i (offRow i other))))

end UniformCut.RAM.Walk

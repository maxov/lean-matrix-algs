import Applications.Cut.Uniform.Trials.Decoder.Setup

/-! Decode the Gaussian prefix and Cauchy suffix in place. The output
slice contains exactly the active coordinates of the mathematical draw. -/
noncomputable section
namespace UniformCut.Grid.Coordinates.Decoder
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic RAMLib.Random.Inverse
open RAMLib.Approximation Observed
variable {n m r w : ℕ}

def program (n m r : ℕ) : Block :=
  .seq (.seq (setup n m r 0 n true) (array CDF.normal)) <|
  .seq (.seq (setup n m r n (72*r*n) false) (array CDF.cauchy)) (.op (.const 0 (.word 0)))

def cost (n m r : ℕ) := (setupTime+(grid n m r true).arrayTime CDF.normal n) +
  ((setupTime+(grid n m r false).arrayTime CDF.cauchy (72*r*n))+1)

def output (r : ℕ) (z : Draw (Fin n)) : List (ℕ ⊕ ℝ) :=
  (List.ofFn fun i => Sum.inr (z.1 i)) ++
  (List.ofFn fun k : Fin (72*r*n) =>
    Sum.inr (z.2 (finProdFinEquiv.symm k).1.val (finProdFinEquiv.symm k).2))

theorem length (z : Draw (Fin n)) : (output r z).length = count n r := by
  simp [output,count]

theorem valid (z : Draw (Fin n)) : ∀ a ∈ output r z, admissible w a = true := by
  intro a h
  simp only [output,List.mem_append,List.mem_ofFn] at h
  rcases h with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl

theorem spec (s : Data real 38) (x : Words.Buffer (count n r) (width r))
    (hr : 0 < r) (fm : m < 2^w) (wide : 2^width r < 2^w) (endFit : count n r < 2^w)
    (cells : ∀ i, s.mem i.val = .inl (x i).val) :
    ∃ t, Exec w (program n m r) s t (cost n m r) ∧ t.regs 0 = .inl 0 ∧
      OutputsSlice t.mem 0 (output r (read m r (layout n r x))) ∧
      (∀ a, count n r ≤ a → t.mem a = s.mem a) := by
  unfold count at endFit
  have fn : n < 2^w := by omega
  let xs (i : Fin n) := x (Fin.castAdd (72*r*n) i)
  let ys (i : Fin (72*r*n)) := x (Fin.natAdd n i)
  obtain ⟨a,ea,ha,ma⟩ := setup_spec (p := 0) (len := n) (kind := true) s hr fn fm wide (by omega)
  obtain ⟨b,eb,_,hb,_,mb⟩ := array_spec (fits hr wide) depth.1 pure.1 ha wide fn
    (by omega) xs (fun i => by rw [ma,zero_add]; exact cells (Fin.castAdd _ i))
  obtain ⟨c,ec,hc,mc⟩ := setup_spec (kind := false) b hr fn fm wide endFit
  obtain ⟨d,ed,_,hd,_,md⟩ := array_spec (fits hr wide) depth.2 pure.2 hc wide
    (by omega) endFit.le ys (fun i => by
      rw [mc,mb _ (Or.inr (by omega)),ma]
      exact cells (Fin.natAdd n i))
  refine ⟨_,(ea.seq eb).seq ((ec.seq ed).seq (exec_word (Nat.two_pow_pos w))),rfl,?_,?_⟩
  · change OutputsSlice d.mem 0 _
    intro i hi
    have bound := hi
    rw [length,count] at bound
    by_cases h : i < n
    · simp only [output]
      rw [List.getElem_append_left (by simpa using h),List.getElem_ofFn,
        md _ (Or.inl (by omega)),mc,hb ⟨i,h⟩,normal_value]
      rfl
    let k : Fin (72*r*n) := ⟨i-n,by omega⟩
    have eq : 0+i = n+k.val := by unfold k; simp; omega
    simp only [output]
    rw [List.getElem_append_right (by simpa using Nat.le_of_not_lt h),
      List.getElem_ofFn,eq,hd k,cauchy_value]
    let y := finProdFinEquiv.symm k
    have index : finProdFinEquiv y = k := finProdFinEquiv.apply_symm_apply _
    simp only [List.length_ofFn,read,decode,Grid.decode,Function.comp_apply,sample,
      show i-n = k.val by rfl, dite_eq_left (show (finProdFinEquiv.symm k).1.val < 72*r from
        (finProdFinEquiv.symm k).1.isLt)]
    rw [(layout_entry x y.1 y.2).2,show finProdFinEquiv (y.1,y.2) = k from index]
    rfl
  intro i hi
  unfold count at hi
  exact (md i (Or.inr hi)).trans (by rw [mc,mb _ (Or.inr (by omega)),ma])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2400000 in
theorem size (n m r : ℕ) : (program n m r).size < 2^16 := by
  simp only [program,setup,compute,load,natural,Registers.size,array,Tabulate.program,element,
    Cslib.Program.Code.size]
  decide

end UniformCut.Grid.Coordinates.Decoder

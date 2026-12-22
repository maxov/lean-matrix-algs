import Algorithms.Laplacian.Factor.Storage.Setup.Input

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

open Refinement (Problem cache number)
variable {w n m M r : ℕ} {s t : D} {a : Problem}
  {supply : Supply (a.n+1) ((a.m+a.n)*r)}

open MatrixAlgorithms.SparseFactor MatrixAlgorithms.Operator

/-- The pivot vector determines the dimension, including for an empty edit list. -/
abbrev Result := Σ n, Raw n n

def resultEnc : ValueEncoding real Result :=
  cellsEnc.comap (fun y => cells y.2.ops y.2.pivot) (by
    rintro ⟨n,F⟩ ⟨m,G⟩ eq
    have both := (encProd COO.triplesEnc vectorEnc).injective
      (show (encProd COO.triplesEnc vectorEnc).encode ((entries F.ops).triples,List.ofFn F.pivot) =
        (encProd COO.triplesEnc vectorEnc).encode ((entries G.ops).triples,List.ofFn G.pivot) from eq)
    have size : n = m := by simpa using congrArg (fun p => p.2.length) both
    subst m
    rw [show F = G from family.inj eq])

theorem result_slice {p : ℕ} {F : Raw n n} (ptr : t.regs 7 = .inl p)
    (store : OutputsSlice t.mem p (cellsEnc.encode (cells F.ops F.pivot)))
    (fit : p+3*F.ops.length+n+5 ≤ 2^w) : slice 7 resultEnc w ⟨n,F⟩ t := by
  refine ⟨p,ptr,by omega,?_,store,?_⟩
  · change p+(cellsEnc.encode (cells F.ops F.pivot)).length ≤ _
    rw [cells_encode,List.length_cons,cells_length]
    omega
  change ∀ v ∈ cellsEnc.encode (cells F.ops F.pivot), admissible w v = true
  rw [cells_encode,cells_length]
  change ∀ v ∈ Sum.inl (3*F.ops.length+n+4) ::
    ((indexEnc.encode (indices (entries F.ops).row) ++
    (indexEnc.encode (indices (entries F.ops).col) ++
      vectorEnc.encode (List.ofFn (entries F.ops).value))) ++
    vectorEnc.encode (List.ofFn F.pivot)), admissible w v = true
  rw [index_cells,index_cells,vector_cells,vector_cells]
  intro v hv
  simp only [List.mem_cons,List.mem_append,List.mem_ofFn] at hv
  rcases hv with rfl|(((rfl|⟨i,rfl⟩)|(rfl|⟨i,rfl⟩)|rfl|⟨i,rfl⟩)|rfl|⟨i,rfl⟩)
  all_goals first | rfl | exact decide_eq_true (by omega)

def solution (b : Request) (y : Result) :=
  ∃ F : Raw b.n b.n, y = ⟨b.n,F⟩ ∧ Represents b.trace F

def ready : Rep real 24 Request := fun w b s =>
  s = MatrixAlgorithms.initial (enc.encode b) ∧ b.r < 2^w ∧ (arena b.toProblem b.r).high < 2^w

def priceOn (b : Request) := budget b.n b.m b.r b.trace

theorem computes : Solves builder ready (slice 7 resultEnc) (fun _ => True)
    solution priceOn (fun s t => ∃ a : Problem, OutputsSlice s.mem 0 (Refinement.enc.encode a) ∧
      OutputsSlice t.mem 0 (Refinement.enc.encode a)) := by
  apply Solves.of_runs
  · intro b _
    have h := Nat.lt_two_pow_self (n := b.r+(arena b.toProblem b.r).high)
    exact ⟨_,_,rfl,lt_of_le_of_lt (Nat.le_add_right _ _) h,
      lt_of_le_of_lt (Nat.le_add_left _ _) h⟩
  · exact fun _ _ _ _ _ h g => h.1.trans g.1.symm
  rintro b _ w s ⟨rfl,wide,fit⟩
  have src := unpack b rfl (initial_slice _) wide fit
  obtain ⟨t,F,run,ok,cap,sys,out,ret,_⟩ := builder_spec b.pos b.positive src
  refine ⟨⟨b.n,F⟩,t,⟨F,rfl,ok⟩,run,result_slice ret out ?_,b.toProblem,src.data,sys⟩
  have eq := (arena b.toProblem b.r).layout
  have off : (arena b.toProblem b.r).tickets = cache b.toProblem+1+1 := rfl
  omega

end
end GraphAlgorithms.Elim.Incidence.Machine

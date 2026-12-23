import Applications.Cut.Uniform.SparseTests.RAM.PriceWork

/-! Traverse a singleton test followed by all the levels for each edge.
Each position emits zero, one or two pairs, in the original stream order. -/
namespace UniformCut.SparseTests.Owners
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {n m q k w b : ℕ} {s t : D} {src dst : Fin m → Fin n}
    {f : Fin k → Fin n → Option (Fin q)}

abbrev Pairs (m q : ℕ) := List ((Fin m ⊕ Fin q) × Fin m)

def send (e : Fin m) (i : Fin q) : (Fin m ⊕ Fin q) × Fin m := (.inr i,e)

def atLevel (src dst : Fin m → Fin n) (f : Fin k → Fin n → Option (Fin q))
    (e : Fin m) (j : Fin (k+1)) : Pairs m q :=
  Fin.cases [(.inl e,e)] (fun l => (emit (f l (src e)) (f l (dst e))).map (send e)) j

def event (src dst : Fin m → Fin n) (f : Fin k → Fin n → Option (Fin q))
    (i : Fin (m*(k+1))) := atLevel src dst f i.divNat i.modNat

theorem event_eq (e : Fin m) (j : Fin (k+1)) :
    event src dst f (finProdFinEquiv (e,j)) = atLevel src dst f e j := by
  change atLevel src dst f (finProdFinEquiv.symm (finProdFinEquiv (e,j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (e,j))).2 = _
  rw [Equiv.symm_apply_apply]

theorem ordered :
    (List.finRange (m*(k+1))).flatMap (event src dst f) =
      entries (List.finRange m) src dst (List.finRange k) f := by
  rw [List.flatMap_def,← List.ofFn_eq_map,List.ofFn_mul,List.flatten_flatten]
  have prod (e : Fin m) (j : Fin (k+1)) (h : e.val*(k+1)+j.val < m*(k+1)) :
      event src dst f ⟨e.val*(k+1)+j.val,h⟩ = atLevel src dst f e j := by
    rw [← event_eq]
    congr 1
    apply Fin.ext
    change e.val*(k+1)+j.val = j.val+(k+1)*e.val
    rw [Nat.mul_comm,Nat.add_comm]
  simp only [prod,List.ofFn_succ,atLevel,Fin.cases_zero,Fin.cases_succ]
  simp only [List.ofFn_eq_map,entries,row,
    List.map_cons,List.map_map,List.map_flatten,Function.comp_def,List.flatMap_def,
    List.flatten_cons,List.singleton_append]
  rfl

theorem arranged {L : Type} (ls : List L) (owner : L → Fin n → Option (Fin q)) :
    entries (List.finRange m) src dst (List.finRange ls.length) (owner ∘ ls.get) =
      entries (List.finRange m) src dst ls owner := by
  have eq : (List.finRange ls.length).map ls.get = ls := by
    rw [← List.ofFn_eq_map,List.ofFn_get]
  unfold entries row
  conv => rhs; rw [← eq]
  simp only [List.flatMap_map,Function.comp_def]

def ids (l : Pairs m q) := finSumFinEquiv ∘ Prod.fst ∘ l.get
def keys (l : Pairs m q) := Prod.snd ∘ l.get

end
end UniformCut.SparseTests.Owners

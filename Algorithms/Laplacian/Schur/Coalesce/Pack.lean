import Algorithms.Laplacian.Schur.Coalesce.Loop
import Algorithms.Matrix.Sparse.Compact

namespace GraphAlgorithms.Coalesce
open MatrixAlgorithms MatrixAlgorithms.Kernel GraphAlgorithms.Elim
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {w n m r c v p q : ℕ} {s t : D} {G : Graph n m}

def pack : Block :=
  .seq (.op (.copy 2 16)) <| .seq (.op (.copy 4 18)) <|
  .seq COO.compact (.op (.store 4 15))

theorem return_spec (ptr : s.regs 4 = .inl (q+COO.height m)) (ret : s.regs 18 = .inl q)
    (dim : s.regs 15 = .inl n) (stored : OutputsSlice s.mem q G.cells) (wide : n < 2^w)
    (room : q+COO.height m < 2^w) :
    ∃ t, Exec w (.op (.store 4 15)) s t 1 ∧ slice 18 enc w ⟨n,m,G⟩ t ∧ (∀ j, j < q → t.mem j = s.mem j) := by
  have wr := Exec.store (k := w) (x := s) (addr := 4) (src := 15) (a := q+COO.height m)
    (by simp [address,ptr,room]) (by rw [dim]; exact decide_eq_true wide)
  have len : G.cells.length = COO.height m := COO.triples_length _
  have sz : m < 2^w := by unfold COO.height COO.weights COO.columns at room; omega
  refine ⟨_,wr,⟨q,ret,by omega,?_,?_,?_⟩,
    fun j hj => Function.update_of_ne (by omega : j ≠ q+COO.height m) _ _⟩
  · change q+(G.cells ++ [Sum.inl (β := ℝ) n]).length ≤ _
    rw [List.length_append,len,List.length_singleton]
    omega
  · apply joinSlices (l := G.cells) (r := [Sum.inl (β := ℝ) n])
    · exact keepSlice stored (fun j hj => Function.update_of_ne (by omega : q+j ≠ q+COO.height m) _ _)
    rw [len,outputsSlice_cons]
    exact ⟨(Function.update_self ..).trans dim,fun i hi => (Nat.not_lt_zero i hi).elim⟩
  change ∀ v ∈ ((indexEnc.encode (indices G.src) ++
    (indexEnc.encode (indices G.dst) ++ vectorEnc.encode (List.ofFn G.weight))) ++ [Sum.inl (β := ℝ) n]),
    admissible w v = true
  rw [index_cells,index_cells,vector_cells]
  intro y hy
  simp only [List.mem_append,List.mem_cons,List.mem_ofFn,List.not_mem_nil,or_false] at hy
  rcases hy with ((rfl|⟨i,rfl⟩)|(rfl|⟨i,rfl⟩)|rfl|⟨i,rfl⟩)|rfl
  all_goals first | rfl | exact decide_eq_true (by omega)

theorem pack_spec {l : Bag n} (h : Slots n q s) (stored : Stored q l s)
    (size : l.length ≤ n*n) (wide : n < 2^w) (fit : limit q (n*n) < 2^w) :
    ∃ t, Exec w pack s t (1+(1+((14*l.length+15)+1))) ∧
      slice 18 enc w ⟨n,l.length,graph l⟩ t ∧ (∀ j, j < q → t.mem j = s.mem j) := by
  have bounds : cols q (n*n) = q+1+n*n+1 ∧ vals q (n*n) = cols q (n*n)+n*n+1 ∧
      limit q (n*n) = vals q (n*n)+n*n := ⟨rfl,rfl,rfl⟩
  let d := (s.set 2 (.inl l.length)).set 4 (.inl q)
  have a := exec_copy (dst := 2) stored.count (by omega : l.length < 2^w)
  have b := exec_copy (s := s.set 2 (.inl l.length)) (dst := 4) (a := 18) (n := q)
    h.ret (by omega : q < 2^w)
  obtain ⟨u,run,last,out,k,mem⟩ := COO.compact_spec (s := d) (A := (graph l).coords)
    (p := q) ⟨h.one,rfl⟩ rfl h.col h.val ⟨stored.data.row,stored.data.col,stored.data.weight⟩
    (by omega) (by omega) (by omega) (by omega) wide
  obtain ⟨t,put,ans,low⟩ := return_spec (G := graph l) last
    ((k 18 (by decide) (by decide)).trans h.ret) ((k 15 (by decide) (by decide)).trans h.dim)
    out wide (by unfold COO.height COO.weights COO.columns; omega)
  exact ⟨_,a.seq (b.seq (run.seq put)),ans,fun j hj => (low _ hj).trans (mem _ (.inl hj))⟩

end
end GraphAlgorithms.Coalesce

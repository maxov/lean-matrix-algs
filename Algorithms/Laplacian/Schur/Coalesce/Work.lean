import Algorithms.Laplacian.Schur.Coalesce.Pack

/-! Deterministic exact compression with quadratic workspace. The edge
budget is the smaller of the input size and the number of vertex pairs. -/
namespace GraphAlgorithms.Coalesce
open MatrixAlgorithms MatrixAlgorithms.Kernel GraphAlgorithms.Elim
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {w n m r c v p q : ℕ} {s t : D} {G : Graph n m}

def program : Block := .seq gather (.seq collect pack)

def compress (a : Network) : Network := ⟨a.n,_,result a.G⟩
def size (a : Network) := a.n*a.n+a.m
def price (a : Network) := 51+20*(a.n*a.n)+17*a.m+14*(compress a).m

def ready : Rep real 24 Network := fun w a s =>
  s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (enc.encode a) ∧
    a.n < 2^w ∧ limit (COO.width a.m+a.n*a.n) (a.n*a.n) < 2^w

theorem computes : Realizes program ready (slice 18 enc) compress price
    (fun s t => ∃ a, OutputsSlice s.mem 0 (enc.encode a) ∧ OutputsSlice t.mem 0 (enc.encode a)) := by
  rintro w ⟨n,m,G⟩ s ⟨zero,data,wide,fit⟩
  change limit (COO.width m+n*n) (n*n) < 2^w at fit
  obtain ⟨d,run,h,tot,md⟩ := gather_spec (G := G) zero data wide
    (by unfold limit vals cols at fit; omega)
  obtain ⟨u,scan,slots,out,mu⟩ := collect_spec h tot wide fit
  have le := simple_bound (totals G)
  have bound : (edges (totals G)).length ≤ n*n :=
    le.trans ((Nat.div_le_self _ _).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1)))
  obtain ⟨t,write,ans,mt⟩ := pack_spec slots out bound wide fit
  refine ⟨_,(run.within.seq (scan.seq write.within)).mono ?_,ans,?_⟩
  · change _ ≤ 51+20*(n*n)+17*m+14*(edges (totals G)).length
    omega
  refine ⟨⟨n,m,G⟩,data,keepSlice data ?_⟩
  intro i hi
  change i < (G.cells ++ [Sum.inl (β := ℝ) n]).length at hi
  rw [List.length_append,Graph.cells,COO.triples_length,List.length_singleton] at hi
  change i < COO.width m at hi
  exact (mt _ (by omega)).trans ((mu _ (by omega)).trans (md _ (by omega)))

theorem start (a : Network) (hw : Cslib.WordRAM.logWidth 8 (size a) ≤ w) :
    ready w a (MatrixAlgorithms.initial (enc.encode a)) := by
  have h := (space_of_width hw).2
  unfold size at h
  have le : a.n ≤ a.n*a.n := Nat.le_mul_self _
  refine ⟨rfl,initial_slice _,by omega,?_⟩
  unfold limit vals cols COO.width COO.height COO.weights COO.columns
  omega

theorem work : UniformComputableInOLogWord enc enc compress size (· + 1) := by
  apply computes.work (k := 8) (c := 52) (by decide) (by decide) (by decide)
  · exact fun a _ hw _ => start a hw
  intro a
  have le : (compress a).m ≤ a.m := length_le a.G
  unfold price size
  omega

theorem sparsify (G : Graph n m) (hw : Cslib.WordRAM.logWidth 8 (n*n+m) ≤ w) :
    ∃ j, ExecutesSlice (M := real) w (program.program 18)
      (.initList (.inl 0) (enc.encode ⟨n,m,G⟩)) (enc.encode (compress ⟨n,m,G⟩)) j ∧
      j ≤ 52+20*(n*n)+17*m+14*(edges (totals G)).length ∧
      ∀ ε : ℝ, 0 ≤ ε → G.Sparsifies (result G) (cap n m) ε := by
  obtain ⟨j,run,le⟩ := computes.executesSlice (start ⟨n,m,G⟩ hw)
    ((show program.size < 2^8 by decide).trans_le
      (Nat.pow_le_pow_right (by decide) (space_of_width hw).1))
  refine ⟨_,run,?_,fun _ => spec G⟩
  change j ≤ 51+20*(n*n)+17*m+14*(edges (totals G)).length+1 at le
  omega

end
end GraphAlgorithms.Coalesce

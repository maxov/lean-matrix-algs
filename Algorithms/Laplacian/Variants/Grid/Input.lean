import Algorithms.Laplacian.Variants.Grid.Decode
import Algorithms.Laplacian.Variants.Tickets.Radix.Build
import Algorithms.Laplacian.Variants.Tickets.Laplacian.Input
import Algorithms.Machine.Randomness.Sampling.Words.Shared

/-! Initial memory contains the graph, demand, four integer parameters
and the output of the random word generator at the future pool address. -/
namespace GraphAlgorithms.Elim.Incidence.Machine.Stream
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section
open MatrixAlgorithms.SparseFactor
open Laplacian (problem prepTime)
open Radix (layout)
open Refinement (cache)

variable {w n m r d R B p : ℕ} {s : D} {a : Refinement.Problem}

theorem address (a : Refinement.Problem) (r : ℕ) :
    let x := layout a r
    first x = cache a+1+1 ∧ second x+(a.n+1)*((a.m+a.n)*r) = x.tickets := by
  simp only [first, second,layout,Radix.place]
  omega

theorem room (a : Refinement.Problem) {r : ℕ}
    (fit : (layout a r).high < 2^w) (cap : d ≤ (a.n+1)*((a.m+a.n)*r)) :
    (layout a r).pool+(a.n+1)+1+2*d < 2^w := by
  have eq := (layout a r).layout
  omega

def convert : Block := .seq Radix.beginRows (.seq pointers decode)

theorem convert_spec {z : ℕ → Fin R}
    (zero : s.regs 0 = .inl 0) (data : OutputsSlice s.mem 0 (Refinement.enc.encode a))
    (num : s.mem (cache a) = .inl r) (alpha : s.mem (cache a+1) = .inl R)
    (limit : s.mem (cache a+1+1) = .inl d) (tape : raw (layout a r) z d s)
    (wide : r < 2^w) (old : (arena a r).high < 2^w) (fit : (layout a r).high < 2^w)
    (cap : d ≤ (a.n+1)*((a.m+a.n)*r)) (large : R < 2^w) (mul : R*((a.m+a.n)*r) < 2^w) :
    ∃ t, Exec w convert s t (46+(13+(43+13*(a.n+1)+46*d))) ∧ t.regs 0 = .inl 0 ∧
      OutputsSlice t.mem 0 (Refinement.enc.encode a) ∧ t.mem (cache a) = .inl r ∧
      Source (layout a r) z d 0 t := by
  obtain ⟨u,init,h,_,base,mem⟩ := Radix.begin_spec zero data num wide old fit
  obtain ⟨off,space⟩ := address a r
  obtain ⟨y,set,plan,ptr,my⟩ := pointers_spec h base space off.symm
    ((congrFun mem _).trans alpha) (d := d) (by rw [off,mem,limit]) large cap fit
  have same := my.trans mem
  obtain ⟨t,work,zt,src,mt⟩ := decode_spec plan ptr
    (z := z) (fun i hi => (congrFun same _).trans (tape i hi)) space cap fit (room a fit cap) large mul
  have low (j) (hj : j ≤ cache a) : t.mem j = s.mem j := (mt j (by omega)).trans (congrFun same j)
  refine ⟨_,init.seq (set.seq work),zt,keepSlice data ?_,(low _ le_rfl).trans num,src⟩
  intro j hj
  rw [Refinement.size] at hj
  exact low _ (by omega)

variable (G : Graph n m) (b : Vec n) (p : ℕ)

def front (r R d : ℕ) : Cells :=
  (((G.cells ++ (.inl n :: List.replicate n (.inl 0))) ++
    vectorEnc.encode (List.ofFn b)) ++ [.inl p]) ++ [.inl r,.inl R,.inl d]

def start (r R d : ℕ) (t : Words.State) : D := Words.shared (front G b p r R d) t

theorem length (r R d : ℕ) :
    (front G b p r R d).length = cache (problem G b p)+3 := by
  have len : G.cells.length = COO.height m := COO.triples_length G.coords
  simp only [front,List.length_append,List.length_cons,List.length_nil,List.length_replicate,
    len]
  rw [vector_length]
  change _ = COO.width m+n+1+n+1+3
  unfold COO.width
  omega

def prepare : Block := .seq Laplacian.prepare convert

theorem prepare_spec {t : Words.State}
    (written : let q := (layout (problem G b p) r).pool
               Words.Written q (n+1+2*d) B (Words.start q (n+1+2*d) B) t)
    (wide : r < 2^w) (old : (arena (problem G b p) r).high < 2^w)
    (fit : (layout (problem G b p) r).high < 2^w)
    (cap : d ≤ (n+1)*((m+n)*r)) (large : 2^B < 2^w) (mul : 2^B*((m+n)*r) < 2^w) :
    let a := problem G b p
    let x := layout a r
    let z := Random.stream (Words.words x.pool (n+1+2*d) B t)
    ∃ y, Exec w prepare (start G b p r (2^B) d t) y (prepTime n+(46+(13+(43+13*(n+1)+46*d)))) ∧
      y.regs 0 = .inl 0 ∧ OutputsSlice y.mem 0 (Refinement.enc.encode a) ∧
      y.mem (cache a) = .inl r ∧ Source x z d 0 y := by
  let a := problem G b p
  let x := layout a r
  have eq := x.layout
  have off : x.tickets = cache a+(n+1)*((m+n)*r)+(n+1)*((m+n)*r)+1+1 := rfl
  have size : cache a = COO.width m+n+1+n+1 := rfl
  change x.high < 2^w at fit
  have h : OutputsSlice (start G b p r (2^B) d t).mem 0 (front G b p r (2^B) d) :=
    Words.front_slice _ _
  unfold front at h
  rw [List.append_assoc,List.append_assoc] at h
  obtain ⟨s,pre,zero,out,mt⟩ := Laplacian.prepare_frame G rfl h (by omega : COO.width m+n < 2^w)
  rw [← List.append_assoc,← List.append_assoc] at out
  obtain ⟨sys,suffix⟩ := MatrixAlgorithms.split (l := Refinement.enc.encode a)
    (r := [.inl r,.inl (2^B),.inl d]) out
  rw [Refinement.size,zero_add,outputsSlice_cons,outputsSlice_cons,outputsSlice_cons] at suffix
  have sep : (front G b p r (2^B) d).length ≤ x.pool := by
    rw [length]
    change cache a + 3 ≤ _
    omega
  have rawData : raw x (Random.stream (Words.words x.pool (n+1+2*d) B t)) d s := by
    intro j hj
    rw [Random.stream_at _ hj]
    exact (mt _ (by omega)).trans (Words.buffer_at sep written ⟨j,hj⟩)
  obtain ⟨y,work,hy⟩ := convert_spec zero sys suffix.1 suffix.2.1 suffix.2.2.1
    rawData wide old fit cap large mul
  exact ⟨y,pre.seq work,hy⟩

end
end GraphAlgorithms.Elim.Incidence.Machine.Stream

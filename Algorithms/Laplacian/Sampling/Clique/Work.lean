import Algorithms.Laplacian.Sampling.Clique.BatchRun
import Algorithms.Laplacian.Sampling.Quantile.Work

/-! The program reads weights, two ticket vectors and endpoint labels, and
returns a fresh coordinate list. The word width also covers vertex IDs. -/
namespace GraphAlgorithms.Elim.Clique
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
open Quantile.Machine (beginAt)
noncomputable section
variable {n p w : ℕ} {a : Star n} {s t : D}

def enc (n : ℕ) : ValueEncoding real (Star n) :=
  (encProd Quantile.Machine.enc indexEnc).comap (fun a => (a.input,indices a.ends)) (by
    rintro ⟨a,u⟩ ⟨b,v⟩ eq
    simp only [Prod.mk.injEq] at eq
    obtain ⟨rfl,e⟩ := eq
    have : u = v := funext fun i => Fin.ext (congrFun (List.ofFn_injective e) i)
    rw [this])

def answer (a : Star n) := a.result.coords.triples

def start : Block :=
  .seq Quantile.Machine.start <|
  .seq (.op (.alu .wordAdd 16 ![4,1])) (.op (.alu .wordAdd 4 ![16,2]))

def base (m : ℕ) := beginAt m+1+m

theorem start_spec (zero : s.regs 0 = .inl 0) (cells : OutputsSlice s.mem 0 ((enc n).encode a))
    (fit : base a.input.n < 2^w) :
    ∃ d, Exec w start s d 10 ∧ Source a (base a.input.n) d ∧ d.mem = s.mem := by
  obtain ⟨vec,ends⟩ := MatrixAlgorithms.split (l := Quantile.Machine.enc.encode a.input)
    (r := indexEnc.encode (indices a.ends)) cells
  have sz : (Quantile.Machine.enc.encode a.input).length = beginAt a.input.n := by
    change (vectorEnc.encode (List.ofFn a.input.w) ++ (vectorEnc.encode (List.ofFn a.input.u) ++
      vectorEnc.encode (List.ofFn a.input.v))).length = _
    rw [List.length_append,List.length_append,MatrixAlgorithms.vector_length,MatrixAlgorithms.vector_length,
      MatrixAlgorithms.vector_length,beginAt]
    omega
  rw [sz,zero_add,index_slice] at ends
  unfold base at *
  obtain ⟨d,run,h,mem⟩ := Quantile.Machine.start_spec zero vec (by omega : beginAt a.input.n < 2^w)
  have ptr := exec_wordAdd (dst := 16) h.dst h.one (by omega : beginAt a.input.n+1 < 2^w)
  let y := d.set 16 (.inl (beginAt a.input.n+1))
  have add := exec_wordAdd (x := y) (a := 16) (b := 2) (dst := 4)
    (u := beginAt a.input.n+1) (v := a.input.n) rfl h.len fit
  obtain ⟨x,wx,lx,X⟩ := h.weights
  obtain ⟨u,wu,lu,U⟩ := h.first
  obtain ⟨v,wv,lv,V⟩ := h.second
  have z : d.regs 0 = .inl 0 :=
    (Frame.reg_of_untouched run.within 0 (by
      simp [Quantile.Machine.start,Cslib.Program.Code.ops,Frame.destination])).trans zero
  exact ⟨_,run.seq (ptr.seq add),⟨⟨⟨h.one,h.len⟩,rfl,⟨x,wx,by omega,X⟩,⟨u,wu,by omega,U⟩,
    ⟨v,wv,by omega,V⟩⟩,z,_,rfl,le_rfl,fun i => (congrFun mem _).trans (ends.2 i)⟩,mem⟩

theorem Result.slice (h : Result a p s t) (fit : p+4*a.input.n+3 < 2^w) (wide : n ≤ 2^w) :
    RAMLib.Algebraic.slice 5 COO.triplesEnc w (answer a) t := by
  let m := a.input.n
  let A := a.result.coords
  have one : OutputsSlice t.mem (p+m) (indexEnc.encode (indices A.row)) :=
    index_slice.mpr ⟨h.h₁,h.data.row⟩
  have two : OutputsSlice t.mem (first p m+m) (indexEnc.encode (indices A.col)) :=
    index_slice.mpr ⟨h.h₂,h.data.col⟩
  have three : OutputsSlice t.mem (second p m+m) (vectorEnc.encode (List.ofFn A.value)) :=
    vector_slice.mpr ⟨h.h₃,h.data.weight⟩
  refine ⟨_,h.ret,by omega,?_,?_,?_⟩
  · rw [answer,COO.triples_length]
    unfold COO.height COO.weights COO.columns
    omega
  · change OutputsSlice t.mem (p+m) (indexEnc.encode (indices A.row) ++
      (indexEnc.encode (indices A.col) ++ vectorEnc.encode (List.ofFn A.value)))
    apply joinSlices one
    rw [index_length,show p+m+(m+1) = first p m+m by unfold first; omega]
    apply joinSlices two
    rw [index_length,show first p m+m+(m+1) = second p m+m by unfold second; omega]
    exact three
  · have ids (f : Fin m → Fin n) : ∀ x ∈ indexEnc.encode (indices f), admissible w x = true := by
      rw [index_cells]
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact decide_eq_true (by omega : m < 2^w)
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact decide_eq_true ((f i).isLt.trans_le wide)
    intro x hx
    change x ∈ indexEnc.encode (indices A.row) ++
      (indexEnc.encode (indices A.col) ++ vectorEnc.encode (List.ofFn A.value)) at hx
    rcases List.mem_append.mp hx with hx|hx
    · exact ids A.row _ hx
    rcases List.mem_append.mp hx with hx|hx
    · exact ids A.col _ hx
    rw [vector_cells] at hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact decide_eq_true (by omega : m < 2^w)
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    rfl

def main : Block := .seq start program

def ready (n : ℕ) : Rep real 24 (Star n) := fun w a s =>
  MatrixAlgorithms.entry (enc n) w a s ∧ base a.input.n+4*a.input.n+3 < 2^w ∧ n ≤ 2^w

theorem realizes (n : ℕ) : Realizes main (ready n) (slice 5 COO.triplesEnc) answer
    (fun a => 10+batchCost a.input.n)
    (fun s t => ∀ m, s.mem 0 = .inl m → Outside s t (base m) (4*m+3)) := by
  rintro w a _ ⟨⟨_,_,rfl⟩,fit,wide⟩
  obtain ⟨d,init,h,mem⟩ := start_spec (a := a) (s := MatrixAlgorithms.initial ((enc n).encode a))
    rfl (initial_slice _) (by omega : base a.input.n < 2^w)
  obtain ⟨t,run,out⟩ := measured h fit wide
  refine ⟨_,init.within.seq run,out.slice fit wide,?_⟩
  intro m hm
  have head : (MatrixAlgorithms.initial ((enc n).encode a)).mem 0 = .inl a.input.n := by
    have inp := initial_slice ((enc n).encode a)
    obtain ⟨vec,_⟩ := MatrixAlgorithms.split (l := Quantile.Machine.enc.encode a.input)
      (r := indexEnc.encode (indices a.ends)) inp
    obtain ⟨x,_⟩ := MatrixAlgorithms.split (l := vectorEnc.encode (List.ofFn a.input.w))
      (r := vectorEnc.encode (List.ofFn a.input.u) ++ vectorEnc.encode (List.ofFn a.input.v)) vec
    exact (vector_slice.mp x).1
  have eq := Sum.inl.inj (head.symm.trans hm)
  subst m
  exact fun i hi => (out.rest _ hi).trans (congrFun mem _)

theorem work (n : ℕ) : UniformComputableInO (enc n) COO.triplesEnc answer (fun a => a.input.n)
    (fun m => 1+m*(1+Nat.clog 2 m))
    (fun a w => Cslib.WordRAM.logWidth 8 (n+a.input.n) ≤ w) := by
  apply (realizes n).workAt (c := 87) (by decide) (by decide)
  · intro a w hw fit
    have room := (space_of_width hw).2
    refine ⟨entry_init (enc n) (fun a => n+a.input.n) a w hw fit,?_,by omega⟩
    unfold base beginAt
    omega
  intro a
  unfold batchCost
  nlinarith

end
end GraphAlgorithms.Elim.Clique

namespace GraphAlgorithms.Elim
open MatrixAlgorithms (Vec D)
open Cslib.GenericRAM MatrixAlgorithms.SparseFactor GraphAlgorithms.Schur
noncomputable section
variable {n w p : ℕ} {s : Store n} {A E : Mat n} {l : List (Fin n)}

/-- A single batch both preserves the elimination invariant and pays for the
new edges on this path. The residual matrix is only a proof object. -/
theorem Valid.ram_step (h : Valid A l s E) (k : Fin n) (u v : Vec (degree s.edges k))
    (hu : ∀ i, u i ∈ Set.Ico 0 1) (hv : ∀ i, v i ∈ Set.Ico 0 1)
    {d : D} (src : Clique.Source (request s.edges k u v hu hv) p d)
    (fit : p+4*degree s.edges k+3 < 2^w) (wide : n ≤ 2^w) :
    let a := request s.edges k u v hu hv
    let t := a.input.pairs
    Valid A (k::l) (s.step k t) (E + s.delta k t) ∧
      ∃ e c, Exec w Clique.program d e c ∧ Clique.Result a p d e ∧
        List.ofFn a.edge = batch s.edges k t ∧ s.batchBudget + c ≤ (s.step k t).batchBudget := by
  obtain ⟨e,⟨c,le,exec⟩,out⟩ := Clique.measured src fit wide
  exact ⟨h.next k _,_,_,exec,out,rfl,Nat.add_le_add_left le _⟩

end
end GraphAlgorithms.Elim

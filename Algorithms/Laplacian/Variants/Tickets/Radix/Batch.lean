import Algorithms.Laplacian.Factor.Storage.Step.Feed
import Algorithms.Laplacian.Sampling.Clique.Bucket
import Algorithms.Laplacian.Elimination.Theory.Incidence.Scan

namespace GraphAlgorithms.Elim.Incidence.Machine.Radix
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {M w n q : ℕ} {s t : D} {x : Arena (n+1) M} {a : Store (n+1)} {k : Fin (n+1)}
  {V dead : Finset (Fin (n+1))} {H : Bag (n+1)} {supply : Supply (n+1) M}
  {v : Fin q → Fin (n+1)}

open Quantile.Machine.Bucket (offset Row)

def low {N M : ℕ} (u : Supply N M) : Supply N M :=
  ⟨u.pick,fun i j => fraction M (u.u i j),fun i j => fraction M (u.v i j)⟩

/-- Leading words sit before the ordinary pivot and fractional arrays. -/
structure Digits {N M : ℕ} (x : Arena N M) (u : Supply N M) (s : D) : Prop where
  room : offset N M ≤ x.u
  left : ∀ i j, s.mem (x.u - offset N M + i.val*M + j.val) = .inl (digit M (u.u i j))
  right : ∀ i j, s.mem (x.v - offset N M + i.val*M + j.val) = .inl (digit M (u.v i j))

theorem Digits.keep (h : Digits x supply s) (mem : ∀ i, i < x.pool → t.mem i = s.mem i) :
    Digits x supply t := by
  have eq := x.layout
  refine ⟨h.room,fun i j => (mem _ ?_).trans (h.left i j),fun i j => (mem _ ?_).trans (h.right i j)⟩
  all_goals have := ticket_bound i M; omega

def sample : Block := .seq mark (.seq feed Clique.Bucket.full)

theorem sample_spec {L : Bag (n+1)}
    (h : Ready x k s) (size : s.regs 19 = .inl M) (left : s.regs 14 = .inl q)
    (len : s.regs 2 = .inl (degree L k)) (ends : Indices s x.ends (endpoint L k))
    (wt : Holds s x.wt (weights L k)) (tape : Loaded x (low supply) s)
    (digits : Digits x supply s) (square : M*M < 2^w)
    (flags : Marked dead x.flags s) (hq : q ≤ n+1) (le : L.length ≤ M)
    (fit : x.high < 2^w) :
    let b := input supply k le
    ∃ d t, ExecWithin w sample s t (2+(14+Clique.Bucket.cost b)) ∧
      Header x t ∧ t.regs 18 = .inl q ∧ t.regs 2 = .inl b.input.n ∧
      Marked (insert k dead) x.flags t ∧ Clique.Result b x.scratch d t ∧
      (∀ i, i < x.scratch → i ≠ x.flags+k.val → t.mem i = s.mem i) := by
  have eq := x.layout
  let b := input supply k le
  have deg : b.input.n ≤ M := fits k le
  have lt := ticket_bound k M
  obtain ⟨u,m,fl,f⟩ := mark_spec h flags fit
  have reader := h.keep (t := u) (by
    intro i hi
    apply f.reg
    exact (show ∀ j : Reg, Fixed j → j ∉ ({10} : Set Reg) by decide) _ hi)
  obtain ⟨d,r,first,second,dst,qleft⟩ := feed_spec reader ((f.reg 19 (by decide)).trans size)
    ((f.reg 14 (by decide)).trans left) hq fit
  have fr := Frame.scratch r.within {i | 4 ≤ i.val ∧ i.val ≤ 11 ∨ i = 17 ∨ i = 18} (by decide)
  have mem (i) (hi : i ≠ x.flags+k.val) : d.mem i = s.mem i :=
    (congrFun fr.mem_eq _).trans (f.mem i hi)
  have hd : Header x d := by
    have old : Header x u := ⟨reader.toPointers,reader.zero,(f.reg 19 (by decide)).trans size⟩
    apply old.keep
    intro i hi
    exact fr.reg i ((show ∀ j : Reg, HighReg j →
      j ∉ {i : Reg | 4 ≤ i.val ∧ i.val ≤ 11 ∨ i = 17 ∨ i = 18} by decide) i hi)
  let U := x.u - offset (n+1) M + k.val*M
  let V := x.v - offset (n+1) M + k.val*M
  have room := digits.room
  have eu : U + offset (n+1) M = x.u+k.val*M := by unfold U; omega
  have ev : V + offset (n+1) M = x.v+k.val*M := by unfold V; omega
  have src : Clique.Bucket.Source (n+1) M w b x.scratch d := by
    refine ⟨⟨⟨⟨hd.one,(fr.reg 2 (by decide)).trans ((f.reg 2 (by decide)).trans len)⟩,
        hd.dim,hd.size,deg,square,by omega,by omega⟩,hd.zero,
      dst,⟨x.wt,(fr.reg 15 (by decide)).trans reader.weight,by omega,?_⟩,
      ⟨U,by rw [eu]; exact first,by omega,?_,?_⟩,
      ⟨V,by rw [ev]; exact second,by omega,?_,?_⟩⟩,
      ⟨x.ends,(fr.reg 16 (by decide)).trans reader.lab,by omega,?_⟩⟩
    · exact fun i => (mem _ (by omega)).trans (wt i)
    · exact fun i => (mem _ (by omega)).trans (digits.left k (i.castLE deg))
    · intro i
      rw [eu]
      exact (mem _ (by omega)).trans (tape.u k (i.castLE deg))
    · exact fun i => (mem _ (by omega)).trans (digits.right k (i.castLE deg))
    · intro i
      rw [ev]
      exact (mem _ (by omega)).trans (tape.v k (i.castLE deg))
    exact fun i => (mem _ (by omega)).trans (ends i)
  obtain ⟨t,run,out⟩ := Clique.Bucket.measured src
    (by omega : x.scratch+4*b.input.n+3 < 2^w) (by omega)
  refine ⟨d,t,m.within.seq (r.within.seq run),
    hd.keep (fun j hj => out.keep j (by unfold Quantile.Machine.Preserved; unfold HighReg at hj; omega)),
    (out.keep 18 (by decide)).trans qleft,(out.keep 2 (by decide)).trans src.len,
    fun j => (out.rest _ (by omega)).trans ((congrFun fr.mem_eq _).trans (fl j)),out,
    fun i hi ne => (out.rest i (.inl hi)).trans (mem i ne)⟩

end
end GraphAlgorithms.Elim.Incidence.Machine.Radix

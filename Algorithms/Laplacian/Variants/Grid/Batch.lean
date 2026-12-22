import Algorithms.Laplacian.Variants.Grid.Feed

namespace GraphAlgorithms.Elim.Incidence.Machine.Stream
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

open Quantile.Machine.Bucket (offset Row)

variable {M R d n w q : ℕ} {x : Arena (n+1) M} {s : D} {z : ℕ → Fin R} {k : Fin (n+1)}
    {a : Store (n+1)} {dead : Finset (Fin (n+1))}

def starAt (z : ℕ → Fin R) (a : Store (n+1)) (k : Fin (n+1)) : Star (n+1) :=
  ⟨Discrete.batchInput _ (weights_pos a.edges k) (Random.block (Discrete.offset a) z),
    endpoint a.edges k⟩

theorem rows (h : Source x z d a.draws s) (valid : a.draws + degree a.edges k ≤ d) :
    let b := (starAt z a k).input
    Quantile.Machine.Bucket.Row (n+1) M b false (first x+a.draws) s ∧
    Quantile.Machine.Bucket.Row (n+1) M b true (second x+a.draws) s := by
  have eq := x.layout
  have space := h.space
  have col : first x+(n+1)*M = second x := rfl
  have eu : first x+a.draws+offset (n+1) M = x.u+a.draws := by unfold offset; omega
  have ev : second x+a.draws+offset (n+1) M = x.v+a.draws := by unfold offset; omega
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals
    intro i
    have lt : a.draws+i.val < d := Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) valid
    try rw [eu]
    try rw [ev]
  · simpa only [left,mul_add,← add_assoc] using! h.a _ lt
  · simpa only [left,mul_add,← add_assoc] using! h.u _ lt
  · simpa only [right,mul_add,← add_assoc] using! h.b _ lt
  · simpa only [right,mul_add,← add_assoc] using! h.v _ lt

def sample : Block := .seq mark (.seq feed Clique.Bucket.full)

theorem sample_spec
    (h : Ready x k s) (size : s.regs 19 = .inl M) (rem : s.regs 14 = .inl q)
    (len : s.regs 2 = .inl (degree a.edges k)) (ends : Indices s x.ends (endpoint a.edges k))
    (wt : Holds s x.wt (weights a.edges k)) (tape : Source x z d a.draws s)
    (valid : a.draws + degree a.edges k ≤ d) (square : M*M < 2^w)
    (flags : Marked dead x.flags s) (hq : q ≤ n+1) (le : a.edges.length ≤ M)
    (fit : x.high < 2^w) :
    let b := starAt z a k
    ∃ y t, ExecWithin w sample s t (2+(18+Clique.Bucket.cost b)) ∧
      Header x t ∧ t.regs 18 = .inl q ∧ t.regs 2 = .inl b.input.n ∧
      Marked (insert k dead) x.flags t ∧ Clique.Result b x.scratch y t ∧
      Source x z d (a.draws + degree a.edges k) t ∧
      (∀ i, i < x.scratch → i ≠ x.flags+k.val → i ≠ cursor x → t.mem i = s.mem i) := by
  have eq := x.layout
  let b := starAt z a k
  have deg : b.input.n ≤ M := fits k le
  have cap := tape.cap
  have space := tape.space
  have col : first x+(n+1)*M = second x := rfl
  have cur : cursor x + 1 = x.u := by unfold cursor; omega
  obtain ⟨u,m,fl,f⟩ := mark_spec h flags fit
  have reader := h.keep (t := u) (by
    intro i hi
    apply f.reg
    exact (show ∀ j : Reg, Machine.Fixed j → j ∉ ({10} : Set Reg) by decide) _ hi)
  have tu := tape.keep (t := u) (fun i hi => f.mem i (by simp; omega))
  obtain ⟨y,r,p₁,p₂,dst,qleft,hd,yl,yw,ye,ty,fr⟩ := feed_spec reader
    ((f.reg 19 (by decide)).trans size) ((f.reg 14 (by decide)).trans rem)
    ((f.reg 2 (by decide)).trans len) tu valid hq fit
  have mem (i) (hi : i ≠ x.flags+k.val) (ne : i ≠ cursor x) : y.mem i = s.mem i :=
    (fr i ne).trans (f.mem i hi)
  let U := first x+a.draws
  let V := second x+a.draws
  have eu : U + offset (n+1) M = x.u+a.draws := by unfold U offset; omega
  have ev : V + offset (n+1) M = x.v+a.draws := by unfold V offset; omega
  have cols := rows tu valid
  have len' : b.input.n = degree a.edges k := rfl
  have src : Clique.Bucket.Source (n+1) M w b x.scratch y := by
    refine ⟨⟨⟨⟨hd.one,yl⟩,hd.dim,hd.size,deg,square,by omega,by omega⟩,hd.zero,
      dst,⟨x.wt,yw,by omega,?_⟩,
      ⟨U,by rw [eu]; exact p₁,by omega,?_⟩,
      ⟨V,by rw [ev]; exact p₂,by omega,?_⟩⟩,
      ⟨x.ends,ye,by omega,?_⟩⟩
    · exact fun i => (mem _ (by omega) (by omega)).trans (wt i)
    · exact ⟨fun i => (fr _ (by omega)).trans (cols.1.high i),
        fun i => (fr _ (by omega)).trans (cols.1.low i)⟩
    · exact ⟨fun i => (fr _ (by omega)).trans (cols.2.high i),
        fun i => (fr _ (by omega)).trans (cols.2.low i)⟩
    exact fun i => (mem _ (by omega) (by omega)).trans (ends i)
  obtain ⟨t,run,out⟩ := Clique.Bucket.measured src
    (by omega : x.scratch+4*b.input.n+3 < 2^w) (by omega)
  refine ⟨y,t,m.within.seq (r.within.seq run),
    hd.keep (fun j hj => out.keep j (by unfold Quantile.Machine.Preserved; unfold HighReg at hj; omega)),
    (out.keep 18 (by decide)).trans qleft,(out.keep 2 (by decide)).trans src.len,
    fun j => (out.rest _ (by omega)).trans ((fr _ (by omega)).trans (fl j)),out,
    ty.keep (fun i hi => out.rest _ (.inl (by omega))),
    fun i hi ne nc => (out.rest i (.inl hi)).trans (mem i ne nc)⟩

end
end GraphAlgorithms.Elim.Incidence.Machine.Stream

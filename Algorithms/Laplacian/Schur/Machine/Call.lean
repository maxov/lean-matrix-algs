import Algorithms.Laplacian.Schur.Machine.Run

namespace GraphAlgorithms.Schur.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel MatrixAlgorithms.SparseFactor
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n w p q r c v : ℕ} {s t : D} {A : Mat n} {k i : Fin n} {l : List (Edit n)}

variable {F : Factor n} {x : Vec n}

abbrev resultPtr (p : ℕ) (F : Factor n) := p+(cells F.ops F.pivot).length

/-- A repeatable, length-prefixed query. Register 15 is the RHS pointer.
Save the factor pointer and restore the query registers on return. -/
def call : Block := .seq (.op (.copy 23 7)) <| .seq (.op (.copy 4 16)) <|
  .seq (.op (.copy 5 15)) <| .seq (Dense.putWord 2) <| .seq SparseFactor.query <|
  .seq (.op (.copy 7 23)) (.op (.copy 2 14))

def queryTime (n z : ℕ) := 34*z+20*n+37

theorem call_spec (h : Prepared p F s) (src : s.regs 15 = .inl q)
    (data : Holds s q x) (sep : q+n ≤ resultPtr p F)
    (room : resultPtr p F+1+n < 2^w) :
    ∃ t, ExecWithin w call s t (queryTime n F.ops.length) ∧ Prepared p F t ∧
      t.regs 15 = .inl q ∧ slice 16 vectorEnc w (List.ofFn (correct F x)) t ∧
      Outside s t (resultPtr p F) (n+1) := by
  let u := resultPtr p F
  have le : p+(cells F.ops F.pivot).length = u := rfl
  have out : u+1+n < 2^w := room
  have before : q+n ≤ u := sep
  have hp : p < 2^w := by omega
  have hn : n < 2^w := by omega
  let b := (((s.set 23 (.inl p)).set 4 (.inl u)).set 5 (.inl q))
  let d := (b.write u (.inl n)).set 4 (.inl (u+1))
  have args : Operator.Args d n n p q (u+1) :=
    ⟨⟨h.one,h.len⟩,h.zero,h.dim,h.ptr,rfl,rfl⟩
  have mem (i : ℕ) (hi : i ≠ u) : d.mem i = s.mem i := by simp [b,d,Data.set,Data.write,hi]
  obtain ⟨e,run,_,ans,save,frame⟩ := SparseFactor.query_spec F.ops F.pivot (w := w) args
    ⟨by omega,by omega,out⟩ (keepSlice h.stored (fun i hi => mem _ (by omega))) (x := x)
    (fun i => (mem _ (by omega)).trans (data i))
  have ptr := exec_copy (dst := 7) (n := p) ((save 23 (by decide)).trans rfl) hp
  have dim := (save 14 (by decide)).trans h.dim
  have restore := exec_copy (s := e.set 7 (.inl p)) (a := 14) (dst := 2) (n := n) dim hn
  have put := Dense.put_spec (s := b) (p := u) (src := 2) (v := n) rfl h.one h.len hn
    (by omega : u+1 < 2^w)
  have src' := exec_copy (s := (s.set 23 (.inl p)).set 4 (.inl u)) (a := 15) (dst := 5)
    (n := q) src (by omega : q < 2^w)
  have dst := exec_copy (s := s.set 23 (.inl p)) (a := 16) (dst := 4)
    (n := u) h.next (by omega : u < 2^w)
  have init := exec_copy (dst := 23) h.ptr hp
  have exec := init.within.seq (dst.within.seq (src'.within.seq (put.within.seq
    (run.seq (ptr.seq restore).within))))
  have keep (i : ℕ) (hi : i < u ∨ u+(n+1) ≤ i) : e.mem i = s.mem i :=
    (frame _ (by omega)).trans (mem _ (by omega))
  have next : e.regs 16 = .inl u := (save 16 (by decide)).trans h.next
  refine ⟨_,exec.mono (by unfold queryTime; dsimp; omega),
    ⟨⟨(save 1 (by decide)).trans h.one,rfl⟩,(save 0 (by decide)).trans h.zero,dim,rfl,
    next,keepSlice h.stored (fun i hi => keep _ (by omega))⟩,(save 15 (by decide)).trans src,
    vector_result (p := u) next (by omega) ?_ ans,keep⟩
  change e.mem u = _
  rw [frame _ (by omega)]
  simp [d,Data.set,Data.write]

end
end GraphAlgorithms.Schur.Machine

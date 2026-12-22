import Algorithms.Solvers.Preconditioning.Step

/-!
# Iterating an algorithm on a live vector

Implement one update while leaving the counter and persistent data alone.
The loop takes care of incrementing the counter, checking the guard and
charging every update at the vector actually reached.
-/
namespace MatrixAlgorithms.Preconditioned
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Operator
noncomputable section

variable {F G : Shape} {A : Family F} {B : Family G} {z : Input F G} {buf : Buffers}
  {update : Block} {f : Vec z.n → Vec z.n} {cost : Vec z.n → ℕ}

/-- A block for a single update on the caller's buffers. -/
def Update (A : Family F) (B : Family G) (z : Input F G) (buf : Buffers)
    (update : Block) (f : Vec z.n → Vec z.n) (cost : Vec z.n → ℕ) : Prop :=
  ∀ i, Realizes update (live A B z buf i) (live A B z buf i) f cost (Changes z buf)

def repeatUpdate (update : Block) : Block :=
  .loop (belowLength 17 16) (.seq update (.op (.alu .wordAdd 17 ![17,1])))

theorem Update.repeat (h : Update A B z buf update f cost) :
    Realizes (repeatUpdate update) (live A B z buf 0) (live A B z buf z.k)
      (f^[z.k]) (fun x => (∑ i ∈ Finset.range z.k, (cost (f^[i] x) + 3)) + 2)
      (Changes z buf) := by
  have body (i : ℕ) (hi : i < z.k) :
      Realizes (.seq update (.op (.alu .wordAdd 17 ![17,1])))
        (live A B z buf i) (live A B z buf (i+1)) f (fun x => cost x + 1) (Changes z buf) := by
    intro w x s hs
    obtain ⟨d,run,⟨hd,next⟩,fr⟩ := h i w x s hs
    have count := exec_wordAdd (dst := 17) hd.idx hd.one (Nat.lt_of_le_of_lt hi hd.fits)
    exact ⟨_,run.seq count.within,⟨⟨⟨⟨hd.zero,hd.one,hd.rows⟩,hd.rate,hd.count,rfl,hd.mat,
      hd.precond,hd.rhs,(Function.update_of_ne hd.saveCur.2 _ _).trans hd.cur,
      (Function.update_of_ne hd.saveImg.2 _ _).trans hd.img,hd.res,hd.corr⟩,
      hd.len,hd.right,hd.data,hd.aux,hd.room,hd.fits,hd.sep,hd.saveCur,hd.saveImg⟩,next⟩,
      ⟨by simp,fr.mem⟩⟩
  simpa only [List.foldl_const,List.length_range] using!
    Realizes.foldRange (c := belowLength 17 16) (m := z.k)
      (live A B z buf) (fun x _ => f x) (fun _ x => cost x + 1)
      (fun _ _ _ _ le d => belowLength_eval d.1.fits le d.1.idx d.1.count)
      body Frame.refl (fun _ _ _ u v => u.trans v)

theorem Update.run {w : ℕ} {s : D} {reuse : Bool}
    (h : Update A B z (standard A B reuse z) update f cost)
    (zero : s.regs 0 = .inl 0) (stored : OutputsSlice s.mem 0 ((enc A B).encode z))
    (room : correction A B reuse z + z.n < 2^w) (fits : z.k < 2^w) :
    ∃ t, ExecWithin w (.seq (setup reuse) (repeatUpdate update)) s t
        ((∑ i ∈ Finset.range z.k, (cost (f^[i] z.x) + 3)) + 22) ∧
      slice 0 vectorEnc w (List.ofFn (f^[z.k] z.x)) t ∧ Changes z (standard A B reuse z) s t := by
  obtain ⟨d,start,ready,mem⟩ := setup_spec A B reuse z zero stored room fits
  obtain ⟨t,run,⟨last,out⟩,frame⟩ := Update.repeat h w z.x d ready
  exact ⟨t,(start.within.seq run).mono (by dsimp only; omega),vector_result last.zero (by omega) last.len out,
    ⟨by simp,fun j hj => (frame.mem _ hj).trans (congrFun mem _)⟩⟩

end
end MatrixAlgorithms.Preconditioned

import Applications.Cut.Uniform.SparseTests.Owners.Pack

/-! Given a dense optional owner table, produce the two packed index
arrays used by pricing and by the fast update. This does not compute a
routing hierarchy or assume its partition properties. -/
namespace UniformCut.SparseTests.Owners
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

variable {n m q k w b : ℕ} {s t : D} {src dst : Fin m → Fin n}
    {f : Fin k → Fin n → Option (Fin q)}

def program : Block := .seq collect pack

def pairs (a : Input) :=
  entries (List.finRange a.m) a.src a.dst (List.finRange a.k) a.labels

theorem pairs_bound (a : Input) : (pairs a).length ≤ a.m*(1+2*a.k) := by
  simpa only [pairs,List.length_finRange] using
    entries_bound (List.finRange a.m) a.src a.dst (List.finRange a.k) a.labels

theorem pairs_extent (a : Input) :
    start a.n a.m a.k+1+(pairs a).length+1+(pairs a).length ≤ limit a.n a.m a.k := by
  have bound := pairs_bound a
  rw [mul_add,mul_one,← mul_assoc,mul_comm a.m 2,mul_assoc] at bound
  unfold limit columns capacity
  rw [mul_add a.m a.k 1,mul_one]
  omega

def size (a : Input) := a.n+a.q+a.k+a.k*a.n+a.m*(a.k+1)+1

def cost (m k z : ℕ) := 34*(m*(k+1))+7*z+37

theorem fit (a : Input) (wide : Cslib.WordRAM.logWidth 8 (size a) ≤ w) :
    8 ≤ w ∧ Space a.n a.m a.k a.q w := by
  obtain ⟨hw,room⟩ := space_of_width wide
  unfold size at room
  have h : a.m ≤ a.m*(a.k+1) := Nat.le_mul_of_pos_right _ (by omega)
  refine ⟨hw,?_,by omega,by omega,by omega⟩
  unfold limit columns capacity start table fields COO.columns
  omega

/-- Both the dense table and the packed coordinates remain available. -/
structure Packed (w : ℕ) (a : Input) (s : D) : Prop where
  coords : slice 18 outputEnc w (result (pairs a)) s
  tests : s.regs 17 = .inl a.q
  ptr : s.regs 18 = .inl (start a.n a.m a.k)
  table : DataAt a.src a.dst a.labels s

theorem program_spec (a : Input) (zero : s.regs 0 = .inl 0)
    (input : OutputsSlice s.mem 0 (enc.encode a)) (space : Space a.n a.m a.k a.q w) :
    ∃ t, ExecWithin w program s t (cost a.m a.k (pairs a).length) ∧
      Packed w a t ∧
      ∀ j, limit a.n a.m a.k ≤ j → t.mem j = s.mem j := by
  obtain ⟨d,run,h,data,cap,mat,rest⟩ := collect_spec (src := a.src) (dst := a.dst)
    (f := a.labels) zero input space
  obtain ⟨t,finish,out,ptr,keep⟩ := pack_spec h data cap space
  exact ⟨_,(run.seq finish.within).mono (by dsimp only [cost,pairs]; omega),⟨out,
    (Frame.saved finish.within 17 (by decide)).trans h.tests,ptr,mat.keep (fun j hj => keep j (.inl hj))⟩,
    fun j hj => (keep j (.inr hj)).trans (rest j hj)⟩

theorem path : Realizes program
    (fun w a s => s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (enc.encode a) ∧
      Space a.n a.m a.k a.q w)
    (slice 18 outputEnc) (fun a => result (pairs a)) (fun a => cost a.m a.k (pairs a).length)
    (fun _ t => ∃ p, t.regs 18 = .inl p) := by
  rintro w a s ⟨zero,input,space⟩
  obtain ⟨t,run,out,_⟩ := program_spec a zero input space
  exact ⟨t,run,out.coords,_,out.ptr⟩

theorem work : UniformComputableInOLogWord enc outputEnc (fun a => result (pairs a)) size id := by
  apply path.work (k := 8) (c := 48) (by decide) (by decide) (by decide)
  · exact fun a w hw _ => ⟨rfl,initial_slice _,(fit a hw).2⟩
  intro a
  have bound : (pairs a).length ≤ a.m*(1+2*a.k) := by
    simpa only [pairs,List.length_finRange] using
      entries_bound (List.finRange a.m) a.src a.dst (List.finRange a.k) a.labels
  rw [mul_add,mul_one,← mul_assoc,mul_comm a.m 2,mul_assoc] at bound
  unfold size cost id
  rw [mul_add a.m a.k 1,mul_one]
  omega

variable {L : Type} (src dst : Fin m → Fin n) (ls : List L) (owner : L → Fin n → Option (Fin q))

def layout : Input := ⟨n,m,ls.length,q,src,dst,owner ∘ ls.get⟩

theorem build (u : Vec m) (wide : Cslib.WordRAM.logWidth 8 (size (layout src dst ls owner)) ≤ w) :
    let xs := entries (List.finRange m) src dst ls owner
    let a := RAM.stream xs u
    ∃ j, ExecutesSlice (M := real) w (program.program 18)
      (.initList (.inl 0) (enc.encode (layout src dst ls owner)))
      (outputEnc.encode (indices a.row,indices a.col)) j ∧ j ≤ cost m ls.length xs.length + 1 := by
  have h := fit _ wide
  have run := path.executesSlice (a := layout src dst ls owner)
    ⟨rfl,initial_slice _,h.2⟩ ((by decide : program.size < 2^8).trans_le
      (Nat.pow_le_pow_right (by decide) h.1))
  dsimp only [pairs,layout] at run
  rw [arranged] at run
  exact run

end
end UniformCut.SparseTests.Owners

import Algorithms.Cut.Uniform.SparseTests.Owners.Pack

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

theorem path : Realizes program
    (fun w a s => s.regs 0 = .inl 0 ∧ OutputsSlice s.mem 0 (enc.encode a) ∧
      Space a.n a.m a.k a.q w)
    (slice 18 outputEnc) (fun a => result (pairs a)) (fun a => cost a.m a.k (pairs a).length)
    (fun _ t => ∃ p, t.regs 18 = .inl p) := by
  rintro w ⟨n,m,k,q,src,dst,f⟩ s ⟨zero,input,space⟩
  obtain ⟨d,run,h,data,cap⟩ := collect_spec (src := src) (dst := dst) (f := f) zero input space
  obtain ⟨t,finish,out⟩ := pack_spec h data cap space
  exact ⟨_,(run.seq finish.within).mono (by dsimp only [cost,pairs]; omega),out,_,out.choose_spec.1⟩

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

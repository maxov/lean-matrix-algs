import Algorithms.Matrix.Order.TournamentSort
import Algorithms.Matrix.Indexed.GatherScatter
import Algorithms.Matrix.Core.Copy
import Algorithms.Matrix.Vector.Total

namespace MatrixAlgorithms.Tournament
open Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
noncomputable section
variable {n w q p i j k : ℕ} {x : Keys} {s d e : D} {t a r : Table}

abbrev resultEnc : ValueEncoding real (List ℕ × List ℕ) := encProd indexEnc indexEnc

def correct (l : List ℝ) (out : List ℕ × List ℕ) :=
  ∃ π : Equiv.Perm (Fin l.length), Monotone (l.get ∘ π) ∧ out = (indices π,indices π.symm)

def start : Block :=
  .seq Vector.singleSetup <| .seq (.op (.copy 7 1)) <|
  .seq (.op (.alu .wordAdd 4 ![1,2])) (.op (.alu .wordAdd 4 ![4,1]))

def finish : Block := .seq (storeAt 2 8 1 2) (storeAt 2 9 4 2)

def program : Block := .seq start (.seq sort finish)

theorem start_spec {v : Vec n} (zero : s.regs 0 = .inl 0)
    (cells : OutputsSlice s.mem 0 (vectorEnc.encode (List.ofFn v)))
    (wide : 8 ≤ w) (room : 5*n+3 < 2^w) :
    ∃ d, Exec w start s d 6 ∧ Input w n 1 (1+n+1) d ∧ Holds d 1 v ∧ d.mem = s.mem := by
  obtain ⟨u,run,h,_,z,data,mem⟩ := Vector.single_spec zero cells wide (by omega)
  have copy := exec_copy (dst := 7) h.one (by omega : 1 < 2^w)
  let y := u.set 7 (.inl 1)
  have endptr := exec_wordAdd (x := y) (dst := 4) (a := 1) (b := 2)
    h.one h.len (by omega : 1+n < 2^w)
  have base := exec_wordAdd (x := y.set 4 (.inl (1+n))) (dst := 4) (a := 4) (b := 1)
    rfl h.one (by omega : 1+n+1 < 2^w)
  exact ⟨_,run.seq (copy.seq (endptr.seq base)),
    ⟨⟨h.one,h.len⟩,z,rfl,rfl,by omega,by omega,by omega⟩,data,mem⟩

private theorem valid_indices (π : Equiv.Perm (Fin n)) (fit : n < 2^w) :
    ∀ v ∈ indexEnc.encode (indices π), admissible w v = true := by
  rw [index_cells]
  intro v hv
  rcases List.mem_cons.mp hv with rfl|hv
  · exact decide_eq_true fit
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
  exact decide_eq_true ((π i).isLt.trans fit)

theorem finish_spec {π : Equiv.Perm (Fin n)} (h : Header w n 1 (1+n+1) s)
    (ranks : Ranks (1+n+1) π s) :
    ∃ d, Exec w finish s d 4 ∧ slice 8 resultEnc w (indices π,indices π.symm) d ∧
      Outside s d (1+n) (2*n+2) := by
  have room := h.room
  have fit : n < 2^w := by omega
  have fst := exec_storeWordAt (tmp := 8) h.one h.len (by omega : 1+n < 2^w)
    (by decide) h.len fit
  let u := (s.set 8 (.inl (1+n))).write (1+n) (.inl n)
  have snd := exec_storeWordAt (s := u) (base := 4) (index := 2) (src := 2) (tmp := 9)
    h.order h.len (by omega : 1+n+1+n < 2^w) (by decide) h.len fit
  let d := (u.set 9 (.inl (1+n+1+n))).write (1+n+1+n) (.inl n)
  have keep (i : ℕ) (a : i ≠ 1+n) (b : i ≠ 1+n+1+n) : d.mem i = s.mem i :=
    (Function.update_of_ne b _ _).trans (Function.update_of_ne a _ _)
  have left : OutputsSlice d.mem (1+n) (indexEnc.encode (indices π)) := by
    refine index_slice.mpr ⟨?_,fun i => (keep _ (by omega) (by omega)).trans (ranks.vertex i)⟩
    simp [d,u,Data.write,Data.set]
  have right : OutputsSlice d.mem (1+n+(indexEnc.encode (indices π)).length)
      (indexEnc.encode (indices π.symm)) := by
    rw [index_length,show 1+n+(n+1) = 1+n+1+n by omega]
    exact index_slice.mpr ⟨by simp [d,Data.write],
      fun i => (keep _ (by omega) (by omega)).trans (ranks.rank i)⟩
  refine ⟨d,fst.seq snd,⟨1+n,rfl,by omega,?_,joinSlices left right,?_⟩,
    fun j hj => keep _ (by omega) (by omega)⟩
  · change 1+n+(indexEnc.encode (indices π) ++ indexEnc.encode (indices π.symm)).length ≤ _
    rw [List.length_append,index_length,index_length]
    omega
  · intro v hv
    exact (List.mem_append.mp hv).elim (valid_indices π fit v) (valid_indices π.symm fit v)

def ready : Rep real 24 (List ℝ) := fun w l s =>
  entry vectorEnc w l s ∧ 5*l.length+3 < 2^w

theorem solves : Solves program ready (slice 8 resultEnc) (fun _ => True) correct
    (fun l => sortTime l.length+10)
    (fun s t => ∀ n, s.mem 0 = .inl n → Outside s t (1+n) (4*n+2)) := by
  apply Solves.of_runs
  · intro l _
    obtain ⟨w,hw,fit⟩ := InputFits.exists_ge (vectorEnc.encode l)
      (Cslib.WordRAM.logWidth 8 l.length)
    obtain ⟨wide,room⟩ := space_of_width hw
    exact ⟨w,_,⟨wide,fit,rfl⟩,by omega⟩
  · rintro l w v s t ⟨⟨_,_,rfl⟩,_⟩ ⟨⟨_,_,rfl⟩,_⟩
    rfl
  · rintro l _ w _ ⟨⟨wide,_,rfl⟩,room⟩
    let s := initial (vectorEnc.encode l)
    have cells : OutputsSlice s.mem 0 (vectorEnc.encode (List.ofFn l.get)) := by
      rw [List.ofFn_get]; exact initial_slice _
    obtain ⟨u,init,h,data,mem⟩ := start_spec rfl cells wide room
    obtain ⟨d,run,env,π,mono,ranks⟩ := sort_spec h data
    obtain ⟨e,last,out,rest⟩ := finish_spec env.toHeader ranks
    refine ⟨_,_,⟨π,mono,rfl⟩,(init.within.seq (run.seq last.within)).mono (by omega),out,?_⟩
    intro n hn
    have eq : l.length = n := Sum.inl.inj ((vector_slice.mp cells).1.symm.trans hn)
    subst n
    intro j hj
    exact (rest _ (by omega)).trans ((env.frame _ (by omega)).trans (congrFun mem _))

theorem work : UniformSearchComputableInOLogWord vectorEnc resultEnc (fun _ => True) correct
    List.length (fun n => n*Nat.log 2 n+n+1) := by
  apply solves.work (k := 8) (c := 59) (by decide) (by decide) (by decide)
  · intro l w _ hw fit
    exact ⟨entry_init vectorEnc List.length l w hw fit,by have := (space_of_width hw).2; omega⟩
  · intro l _
    rw [sort_bound]
    omega



/-- One result at all permitted widths, including empty and tied inputs. -/
theorem run (l : List ℝ) :
    ∃ π : Equiv.Perm (Fin l.length), Monotone (l.get ∘ π) ∧
      ∀ w, 8 ≤ w → 5*l.length+3 < 2^w → InputFits w (vectorEnc.encode l) →
        ∃ b, ExecutesSlice (M := real) w (program.program 8)
          (.initList (.inl 0) (vectorEnc.encode l)) (resultEnc.encode (indices π,indices π.symm)) b ∧
          b ≤ 24 + 59*l.length + 19*(l.length*Nat.log 2 l.length) := by
  obtain ⟨_,⟨π,mono,rfl⟩,spec⟩ := solves l trivial
  refine ⟨π,mono,?_⟩
  intro w wide room fit
  obtain ⟨_,⟨_,le,exec⟩,ans,_⟩ := spec w _ ⟨⟨wide,fit,rfl⟩,room⟩
  have pc : program.size < 2^w := lt_of_lt_of_le (by decide : program.size < 2^8)
    (Nat.pow_le_pow_right (by decide) wide)
  simp only [sort_bound] at le
  exact ⟨_,ans.halt exec pc,by omega⟩


theorem empty :
    ∃ b, ExecutesSlice (M := real) 8 (program.program 8)
      (.initList (.inl 0) (vectorEnc.encode [])) (resultEnc.encode ([],[])) b ∧ b ≤ 24 := by
  obtain ⟨π,_,exec⟩ := run []
  simpa [indices] using exec 8 le_rfl (by decide) (by
    refine ⟨by decide,?_⟩
    change ∀ v ∈ ([.inl 0] : Cells), admissible 8 v = true
    simp [admissible])

end
end MatrixAlgorithms.Tournament

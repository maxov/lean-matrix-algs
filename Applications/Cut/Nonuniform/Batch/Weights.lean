import Applications.Cut.Nonuniform.Batch.Factor

/-! Views of the relocated tail. The score loop reads the bit prefix
by the actual coordinate and scale counts computed at run time. -/
namespace SC.BatchRAM
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open SC.TrialRAM (X Prog bank view lift high low)
open SC.Scores (Q)
open MatrixAlgorithms.Dense (flat flat_apply)

variable {n w p q i j t : ℕ} {s b c : X} {a : Input}

abbrev Payload (s : X) (a : Input) := OutputsSlice s.mem (destination a) (cells a)

structure Decoded (s : X) (w : ℕ) (a : Input) : Prop where
  trials : s.mem (destination a) = .inl a.m
  C : ArrayAt (view s) w (cap a) (flat (Matrix.of a.C))
  D : ArrayAt (view s) w (dem a) (flat (Matrix.of a.D))
  bits : ∀ j (hj : j < a.tape.length), s.mem (signs a+j) = .inl a.tape[j].toNat

theorem decode (fit : Fits w a) (h : Payload s a) : Decoded s w a := by
  have room : rows a < 2^w := (Nat.le_add_right ..).trans_lt fit.fits
  rw [rows_eq] at room
  unfold signs dem cap at room
  rw [Payload,payload_cells,outputsSlice_cons] at h
  obtain ⟨num,all⟩ := h
  obtain ⟨c,rest⟩ := splitCells all
  obtain ⟨d,bits⟩ := splitCells rest
  have len (v : Fin a.n → Fin a.n → ℚ) :
      (Rational.vector.encode (Scores.entries (Matrix.of v))).length = a.n*a.n+1 := by
    rw [Scores.entries,vectorCells,List.length_cons,List.length_ofFn]
  rw [len] at d
  rw [len,len,tape_cells,outputsSlice_cons] at bits
  refine ⟨num,⟨by unfold cap; omega,?_⟩,⟨by unfold dem cap; omega,?_⟩,?_⟩
  · rw [cap,show destination a+2 = destination a+1+1 by omega]
    exact (vectorSlice.mp c).2
  · have e : dem a = destination a+1+(a.n*a.n+1)+1 := by unfold dem cap; omega
    rw [e]
    exact (vectorSlice.mp d).2
  · intro j hj
    have e : signs a = destination a+1+(a.n*a.n+1)+(a.n*a.n+1)+1 := by
      unfold signs dem cap
      omega
    rw [e]
    have z := bits.2 j (by simpa using hj)
    rw [List.getElem_map] at z
    exact z

theorem keepPayload (h : Payload s a)
    (eq : ∀ j, destination a ≤ j → j < rows a → b.mem j = s.mem j) : Payload b a := by
  intro i hi
  have bound : i < count a := hi
  exact (eq _ (by omega) (by unfold rows; omega)).trans (h i hi)

theorem keepFactor (h : Stored s w a) (free : low a.n ≤ startFactor a)
    (eq : ∀ j, low a.n ≤ j → j < ceiling a → b.mem j = s.mem j) : Stored b w a := by
  refine ⟨h.fit,?_⟩
  intro u
  have le : (factor a.A).1*a.n ≤ ceiling a := by
    have pos : 0 < low a.n := by unfold low MeshRAM.inner MeshRAM.keys MeshRAM.table; omega
    unfold startFactor at free
    omega
  exact (eq _ (by omega) (by unfold startFactor; omega)).trans (h.cell u)

end SC.BatchRAM

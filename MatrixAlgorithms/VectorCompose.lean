import MatrixAlgorithms.Total

/-! Exact vector addition, composition and reuse of both input buffers. -/
namespace MatrixAlgorithms.Vector
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic Kernel
noncomputable section

variable {w : ℕ} {s : D} {a : PairInput}

/-- Exact assembled time, even when arbitrary memory follows the pair. -/
theorem add_exact (zero : s.regs 0 = .inl 0) (h : OutputsSlice s.mem 0 (pairEnc.encode a))
    (wide : 8 ≤ w) (room : (pairEnc.encode a).length ≤ 2^w) :
    ExecutesSlice (M := real) w (addProgram.program 0) ⟨0,s⟩
      (vectorEnc.encode (sum a)) (10*a.n+9) := by
  obtain ⟨d,setup,ready,_⟩ := pair_setup zero h wide room
  obtain ⟨t,run,_,out,_⟩ := add_step ready
  rw [show 10*a.n+9 = 5+(1+(a.n*10+2))+1 by omega]
  exact out.halt (setup.seq run) (lt_of_lt_of_le (by decide : addProgram.size < 2^8)
    (Nat.pow_le_pow_right (by decide) wide))

theorem undercharge (zero : s.regs 0 = .inl 0) (h : OutputsSlice s.mem 0 (pairEnc.encode a))
    (wide : 8 ≤ w) (room : (pairEnc.encode a).length ≤ 2^w) :
    ¬∃ t ≤ 10*a.n+8, ExecutesSlice (M := real) w (addProgram.program 0) ⟨0,s⟩
      (vectorEnc.encode (sum a)) t := by
  rintro ⟨t,le,run⟩
  obtain ⟨_,h₁⟩ := run.executes
  obtain ⟨_,h₂⟩ := (add_exact zero h wide room).executes
  have := (h₁.unique h₂).2
  omega

def twice (a : PairInput) := List.ofFn (fun i => a.x i + 2 * a.y i)
def twiceProgram : Block := .seq addProgram Kernel.add

theorem twice_time : Realizes twiceProgram (entry pairEnc) (slice 0 vectorEnc) twice
    (fun a => 20*a.n+11) vectorFrame := by
  rintro w a _ ⟨wide,fit,rfl⟩
  obtain ⟨d,setup,ready,mem⟩ := pair_setup (a := a) rfl (initial_slice _) wide fit.1
  obtain ⟨t,first,again,_,rest⟩ := add_step ready
  obtain ⟨u,second,_,out,frame⟩ := add_step again
  have eq : sum (intermediate a) = twice a := by
    apply congrArg List.ofFn
    funext i
    change a.x i + a.y i + a.y i = a.x i + 2 * a.y i
    rw [two_mul,add_assoc]
  rw [eq] at out
  refine ⟨u,((setup.seq first).seq second).within.mono (by dsimp [intermediate]; omega),out,?_⟩
  intro n hn i hi
  have hd := (congrFun mem 0).trans hn
  exact (frame n ((rest n hd 0 (by omega)).trans hd) i hi).trans
    ((rest n hd i hi).trans (congrFun mem i))

theorem twice_work : RealComputableInO twice (· + 1) PairInput.n :=
  twice_time.work (k := 8) (c := 20) (by decide) (by decide) (by decide)
    (entry_init pairEnc _) (fun _ => by omega)

def square : Block := reduce (.seq (loadAt 8 10 4 3) (.op (.alu .mul 8 ![8,8])))

theorem square_spec {n p : ℕ} {x : Vec n} (head : Bounds s n) (base : s.regs 4 = .inl p)
    (fit : n < 2^w) (room : p+n ≤ 2^w) (hx : Holds s p x) :
    ∃ t, ExecWithin w square s t (7*n+4) ∧ t.regs 11 = .inr (dotProduct x x) ∧
      Keep s t ∧ t.mem = s.mem := by
  rw [show 7*n+4 = 1+(1+(n*(3+4)+2)) by omega]
  apply reduce_spec (b := 3) (fun i => x i * x i) head fit
  intro i d keep mem idx
  have read := exec_loadFieldAt (dst := 8) (tmp := 10) ((keep 4 (by decide)).trans base) idx
    (by omega : p+i.val < 2^w) ((congrFun mem _).trans (hx i))
  refine ⟨_,(read.seq (exec_mul (dst := 8) (a := 8) (b := 8) (x := x i) (y := x i) rfl rfl)).within,
    rfl,idx,rfl,?_,rfl⟩
  intro l hl
  obtain ⟨_,h8,_,h10,_⟩ := protected_ne hl
  simp [Data.set,h8,h10]

def squaredNorm (v : List ℝ) := dotProduct v.get v.get

theorem squaredNorm_eq (v : List ℝ) : squaredNorm v = ∑ i, (v.get i)^2 := by
  simp [squaredNorm,dotProduct,pow_two]

theorem square_time : Realizes (scalarProgram 11 square) (entry vectorEnc) (slice 0 encReal)
    squaredNorm (fun v => 7*v.length+8) (Frame Set.univ {0}) :=
  reduction_time 11 (cost := fun v => 7*v.length+4) List.length List.get (by simp)
    (fun _ _ _ => square_spec)

theorem square_work : RealComputableInO squaredNorm (· + 1) List.length :=
  square_time.work (k := 8) (c := 9) (by decide) (by decide) (by decide)
    (entry_init vectorEnc _) (fun _ => by omega)

def squaredSum (a : PairInput) := dotProduct (a.x+a.y) (a.x+a.y)
def squaredProgram : Block := .seq addProgram (.seq square (.op (.store 0 11)))

theorem squared_time : Realizes squaredProgram (entry pairEnc) (slice 0 encReal) squaredSum
    (fun a => 17*a.n+13) (fun s t => ∀ n, s.mem 0 = .inl n → Outside s t 0 (n+1)) := by
  rintro w a _ ⟨wide,fit,rfl⟩
  obtain ⟨d,setup,ready,mem⟩ := pair_setup (a := a) rfl (initial_slice _) wide fit.1
  obtain ⟨t,first,⟨h,_⟩,_,rest⟩ := add_step ready
  have room : a.n+1 < 2^w := h.room
  obtain ⟨u,run,acc,ret,data⟩ := square_spec h.toBounds h.left
    (by change a.n < 2^w; omega) (by change 1+a.n ≤ 2^w; omega) h.values
  obtain ⟨v,write,out,frame⟩ := storeScalar (K := ℝ) (less := fun x y => some (decide (x < y)))
    (r := 24) 0 11 w (squaredSum a) u ⟨(ret 0 (by decide)).trans h.zero,acc⟩
  refine ⟨v,((setup.seq first).within.seq (run.seq write)).mono
    (by dsimp [intermediate]; omega),out,?_⟩
  intro n hn i hi
  exact (frame.mem _ (by simp; omega)).trans ((congrFun data i).trans
    ((rest n ((congrFun mem 0).trans hn) i (by omega)).trans (congrFun mem i)))

theorem squared_work : RealComputableInO squaredSum (· + 1) PairInput.n :=
  squared_time.work (k := 8) (c := 17) (by decide) (by decide) (by decide)
    (entry_init pairEnc _) (fun _ => by omega)

end
end MatrixAlgorithms.Vector

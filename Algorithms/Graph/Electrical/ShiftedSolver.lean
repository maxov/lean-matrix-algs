import Algorithms.Graph.LapMatrix.Solve
import Algorithms.Graph.Electrical.Theory.Cut

/-! A shifted solver prepares a persistent interval after the edge arrays
and the input vector. Only that interval is needed across new right-hand
sides. The readout can overwrite all of the result and temporary storage. -/
namespace GraphAlgorithms.Electrical
open MatrixAlgorithms MatrixAlgorithms.Kernel LapMatrix
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib RAMLib.Algebraic
open scoped Matrix
noncomputable section

variable {n m w p : ℕ} {s t : D} {G : Graph n m} {x y : Vec n} {S : Finset (Fin n)}

abbrev stored (G : Graph n m) (x : Vec n) (s : D) :=
  OutputsSlice s.mem 0 (enc.encode ⟨n,m,G,x⟩)

abbrev flow (p n : ℕ) := p+1+n
abbrev mass (p n m : ℕ) := flow p n+1+m

structure ShiftedSolver where
  setup : Block
  call : Block
  setupCost : ℕ → ℕ → ℕ
  callCost : ℕ → ℕ → ℕ
  cache : ℕ → ℕ → ℕ
  extra : ℕ → ℕ → ℕ
  ready : ∀ {n m}, Graph n m → D → Prop
  stable : ∀ {n m} {G : Graph n m} {s t}, ready G s →
    (∀ i, stop n m ≤ i → i < stop n m + cache n m → t.mem i = s.mem i) → ready G t
  setup_spec : ∀ {n m w} {G : Graph n m} {x : Vec n} {s : D}, s.regs 0 = .inl 0 → stored G x s →
    mass (stop n m+cache n m) n m + 1 + extra n m < 2^w →
    ∃ t, ExecWithin w setup s t (setupCost n m) ∧ t.regs 0 = .inl 0 ∧
      stored G x t ∧ ready G t
  call_spec : ∀ {n m w} {G : Graph n m} {x : Vec n} {s : D}, s.regs 0 = .inl 0 →
    stored G x s → ready G s → mass (stop n m+cache n m) n m + 1 + extra n m < 2^w →
    ∃ t y, ExecWithin w call s t (callCost n m) ∧ t.regs 0 = .inl 0 ∧ stored G x t ∧
      ready G t ∧ Elimination.Solution y (stop n m+cache n m) t ∧ (1+G.lap) *ᵥ y = x

namespace Direct

abbrev inv (n m : ℕ) := destInv true n m
abbrev ret (n m : ℕ) := stop n m + (n*n+n*n)

def setup : Block := .seq (prepare true) Elimination.inverse
def setupCost (n m : ℕ) := assembleTime true n m + Elimination.invTime n

theorem setup_spec (zero : s.regs 0 = .inl 0) (data : stored G x s)
    (room : mass (ret n m) n m + 1 + n*n < 2^w) :
    ∃ t, Exec w setup s t (setupCost n m) ∧ t.regs 0 = .inl 0 ∧
      stored G x t ∧ Holds t (inv n m) (Dense.flat (P G)) := by
  have ptr : inv n m = stop n m+n*n := rfl
  unfold mass flow ret at room
  have space : Elimination.Space w n (stop n m) (inv n m) :=
    ⟨le_rfl,by unfold Elimination.scratch; omega⟩
  obtain ⟨d,startup,args,_,mat,frame⟩ := prepare_spec true zero data
    (by change inv n m < 2^w; omega)
  have eq : matrix true ⟨n,m,G,x⟩ = 1+G.lap := by
    simp [matrix,shift,show (1 : Vec n) = fun _ => 1 from rfl]
  rw [eq] at mat
  obtain ⟨t,run,out,rest⟩ := Elimination.inverse_spec space args mat
  have all : Exec w setup s t (setupCost n m) := startup.seq run
  refine ⟨_,all,(Frame.saved all.within 0 (by decide)).trans zero,keepSlice data ?_,out.data⟩
  intro i hi
  rw [length] at hi
  change i < stop n m at hi
  exact (rest _ (by omega)).trans (frame _ (.inl (by rw [zero_add]; exact hi)))

def point : Block :=
  .seq COO.locate <| .seq (.op (.load 14 14)) <| .seq (.op (.copy 15 12)) <|
  .seq (.op (.alu .wordAdd 6 ![12,14])) <| .seq (.op (.alu .wordMul 2 ![14,14]))
    (.op (.alu .wordAdd 6 ![6,2]))

def call : Block := .seq point Elimination.query
def callCost (n _m : ℕ) := 15+Elimination.queryTime n

theorem call_spec (zero : s.regs 0 = .inl 0) (data : stored G x s)
    (ready : Holds s (inv n m) (Dense.flat (P G)))
    (room : mass (ret n m) n m + 1 + n*n < 2^w) :
    ∃ t, Exec w call s t (callCost n m) ∧ t.regs 0 = .inl 0 ∧ stored G x t ∧
      Holds t (inv n m) (Dense.flat (P G)) ∧ Elimination.Solution (P G *ᵥ x) (ret n m) t := by
  have ptr : inv n m = stop n m+n*n := rfl
  have a : stop n m = COO.width m+n := rfl
  have b : inv n m+n*n = ret n m := by unfold ret; omega
  unfold mass flow at room
  obtain ⟨len,_,dim,rhs⟩ := unpack data
  change s.mem (COO.height m) = .inl n at dim
  have wf : COO.width m < 2^w := by omega
  have nf : n < 2^w := by omega
  obtain ⟨d,loc,h,mem⟩ := COO.locate_spec (z := m) zero len wf
  have init : ∃ u, Exec w point s u 15 ∧ Bounds u (n*n) ∧
      u.regs 6 = .inl (inv n m) ∧ u.regs 14 = .inl n ∧ u.regs 15 = .inl (COO.width m) ∧
      u.mem = s.mem := by
    unfold point
    refine ⟨_,thenDo 5 loc <| thenDo 4
      (exec_read h.h ((congrFun mem _).trans dim) (by unfold COO.width at wf; omega)
        (decide_eq_true nf)) <|
      thenDo 3 (exec_copy (by exact h.w) wf) <|
      thenDo 2 (exec_wordAdd (u := COO.width m) (v := n) (by exact h.w) rfl (by omega)) <|
      thenDo 1 (exec_wordMul (i := n) (j := n) rfl rfl nf nf (by omega))
        (exec_wordAdd (u := stop n m) (v := n*n) rfl rfl (by omega)),
      ⟨h.one,rfl⟩,rfl,rfl,rfl,mem⟩
  obtain ⟨u,start,head,mat,rows,vec,same⟩ := init
  obtain ⟨t,run,ans,rest⟩ := Elimination.query_spec head.len le_rfl head mat rows vec
    (A := P G) (x := x) (fun i => (congrFun same _).trans (ready i))
    (fun i => (congrFun same _).trans (rhs i)) (by omega)
    (by omega : inv n m+n*n+1+n < 2^w)
  have full : Exec w call s t (callCost n m) := start.seq run
  rw [b] at ans
  refine ⟨_,full,(Frame.saved full.within 0 (by decide)).trans zero,keepSlice data ?_,?_,ans⟩
  · intro i hi
    rw [length] at hi
    change i < stop n m at hi
    exact (rest _ (by omega)).trans (congrFun same _)
  · intro i
    exact (rest _ (by omega)).trans ((congrFun same _).trans (ready i))

end Direct

def dense : ShiftedSolver where
  setup := Direct.setup
  call := Direct.call
  setupCost := Direct.setupCost
  callCost := Direct.callCost
  cache n _ := n*n+n*n
  extra n _ := n*n
  ready {n m} G t := Holds t (Direct.inv n m) (Dense.flat (P G))
  stable := by
    intro n m G s t ready eq i
    have ptr : Direct.inv n m = stop n m+n*n := rfl
    exact (eq _ (by omega) (by omega)).trans (ready i)
  setup_spec := by
    intro n m w G x s zero data room
    obtain ⟨t,run,out⟩ := Direct.setup_spec zero data room
    exact ⟨_,run.within,out⟩
  call_spec := by
    intro n m w G x s zero data ready room
    obtain ⟨t,run,z,input,g,ans⟩ := Direct.call_spec zero data ready room
    exact ⟨_,_,run.within,z,input,g,ans,solve G x⟩

end
end GraphAlgorithms.Electrical

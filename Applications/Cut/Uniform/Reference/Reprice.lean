import Applications.Cut.Uniform.Reference.Evaluate

/-! Rebuild the request from the current cut and weights. The counter
survives both the private pricing workspace and the assembly passes. -/
noncomputable section
namespace UniformCut.RAM.Numerical.Board
open MatrixAlgorithms GraphAlgorithms SparseTests RAMLib RAMLib.Registers RAMLib.Online.Flat
open Cslib.GenericRAM.Algebraic RAMLib.Algebraic
variable {n m k q w p j : ℕ} {b : Board n m (Fin q) (Fin k)} {s : Data 25} {σ : Active b}
local notation "A" => rateBase n m k p
local notation "U" => p+n+COO.width m
local notation "arena" => Pricing.arena n m k (U)

def reprice (n m k p : ℕ) : CPU 25 :=
  let u := p+n+COO.width m
  .seq (evaluate n m k p u (Owners.limit n m k)) <|
  .seq (rename (localReg 1) (Pricing.price m (u+m) u (Pricing.arena n m k u))) <|
  .seq (prepare n m k p) (submit n m k p)

def repriceTime (n m k : ℕ) :=
  17*m+9*n+26 + Pricing.cost (m+k*n) m (m*(1+2*k)) + (Assembly.time n m+4) + (21*m+38*n+85)

theorem Position.reprice (h : Position p w s b σ.val)
    (wide : ticketWidth n ≤ w) (idx : s.regs 8 = .inl j) (fit : j < 2^w) :
    ∃ y : Exit 25, Cslib.GenericRAM.ExecWithin w (Board.reprice n m k p) s y.2
      (repriceTime n m k) ∧ Pending p w y b σ ∧ y.1 = s.regs 8 := by
  obtain ⟨gap,high⟩ := h.regions
  obtain ⟨u,score,val,mem,key,num,ptr,_⟩ := h.evaluate (S := σ.val.X)
    (fun i => (Clipping.positive b.cert i).le) h.clipped h.incumbent (by omega) (by omega)
  have now := h.keep num ptr (fun i _ => congrFun mem i)
  have room := h.room
  have top : (A) < 2^w := by omega
  obtain ⟨v,go,quote,region,ret,saved,res,low⟩ := b.price σ.val h.tests h.levels
    now.resident h.before top
  obtain ⟨d,run,eq,_⟩ := invokeWithin (x := u) (Nat.le_add_right 24 1) go
  subst v
  have priced : Position p w d b σ.val := now.keep
    (res.tests.trans now.resident.tests.symm) (res.packed.trans now.resident.packed.symm)
    (fun i hi => low i (.inl hi))
  obtain ⟨a,addr,_,_,stored,_⟩ := quote
  have last : a+1+m ≤ A := (region _ addr).2
  have head : COO.columns m+m ≤ COO.width m := by unfold COO.width COO.height COO.weights; omega
  obtain ⟨t,prep,out,fr⟩ := Assembly.preserve_spec (s := view (localReg 1) d)
    (b := b) (state := σ.val) (u := (U)) (r := 1) (c := COO.columns m)
    priced.packed.table.row priced.packed.table.col priced.clipped addr (vector_slice.mp stored).2
    (saved.trans val) (ret.trans (key.trans idx)) fit (by omega) (by omega) last (by omega) room
  obtain ⟨e,make,eq,_⟩ := invokeWithin (x := d) (Nat.le_add_right 24 1) prep
  subst t
  have next : Assembled p w (e.regs 8,e) b σ :=
    ⟨priced.keep fr.tests fr.coord (fun i hi => fr.low i (hi.trans_le ((Nat.le_add_right _ 24).trans (Nat.le_add_right ..)))),rfl,out⟩
  obtain ⟨f,send,input,keep⟩ := submit_spec (y := (e.regs 8,e)) next.held.packed out wide h.fit
  refine ⟨(f.regs 8,f),((score.seq (run.seq (make.seq send))).mono ?_),
    ⟨next.keep rfl keep,wide,input⟩,keep.index.trans (fr.index.trans (ret.trans key))⟩
  have small := count_le b h.tests h.levels
  have count : b.coordinates.length ≤ m*(1+2*k) := Owners.pairs_bound _
  clear * - small count
  unfold repriceTime Pricing.cost Pricing.time
  omega

end UniformCut.RAM.Numerical.Board

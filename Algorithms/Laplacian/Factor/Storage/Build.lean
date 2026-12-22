import Algorithms.Laplacian.Factor.Storage.Setup.Start

namespace GraphAlgorithms.Elim.Incidence.Machine
open MatrixAlgorithms MatrixAlgorithms.Kernel Cslib.GenericRAM Cslib.GenericRAM.Algebraic
open RAMLib RAMLib.Algebraic
noncomputable section

open Refinement (Problem cache number)
variable {w n m M r : ℕ} {s t : D} {a : Problem}
  {supply : Supply (a.n+1) ((a.m+a.n)*r)}

def initializeRows : Block := .seq start <| .seq clear (.seq populate seed)
def initTime (n m r : ℕ) := 67+18*n+(m+n)*(17+27*r)

theorem initialize_nonneg_spec (nn : ∀ i, 0 ≤ a.x i) (hr : 0 < r)
    (zero : s.regs 0 = .inl 0) (data : OutputsSlice s.mem 0 (Refinement.enc.encode a))
    (count : s.mem (cache a) = .inl r) (tape : Loaded (arena a r) supply s)
    (wide : r < 2^w) (fit : (arena a r).high < 2^w) :
    let x := arena a r
    let z := Elim.setupNonneg a.G a.x nn r hr
    ∃ t, ExecWithin w initializeRows s t (initTime a.n a.m r) ∧
      State x supply (Elim.active a.n) Fin.succ z ∅ z.edges t ∧
      (∀ i, i < x.pool → t.mem i = s.mem i) := by
  let x := arena a r
  have eq := x.layout
  have off : x.tickets = cache a+1+1 := rfl
  have posn : COO.width a.m+a.n ≤ cache a := by
    unfold cache number LapMatrix.start LapMatrix.rhs LapMatrix.stop
    simp
    omega
  obtain ⟨u,run,header,h,base,mu⟩ := start_spec zero data count wide fit
  change x.high < 2^w at fit
  obtain ⟨v,init,hv,flags,empty,kv,mv⟩ :=
    clear_spec (x := x) h (by omega) base fit
  have bound := Nat.le_mul_of_pos_left ((a.m+a.n)*r) (Nat.succ_pos a.n)
  obtain ⟨y,scan,rows,ky,my⟩ := populate_spec hv nn hr empty bound
    (by omega : x.ends < 2^w)
  have hy := header.keep (t := y) (fun j hj =>
    (ky j ((show ∀ j : Reg, HighReg j → Retain j by decide) j hj)).trans (kv j hj))
  have low (i) (hi : i < x.pool) : y.mem i = s.mem i :=
    (my i (.inl (by omega))).trans ((mv i (.inl (by omega))).trans (congrFun mu i))
  have marked : Marked (N := a.n+1) ∅ x.flags y :=
    fun i => (my _ (.inl (by omega))).trans (flags i)
  have size := split_size (Schur.grounded a.G a.x nn) r hr
  obtain ⟨t,more,out,mt⟩ := seed_spec hy (tape.keep low) rows marked size fit
  refine ⟨_,(run.within.seq (init.within.seq (scan.seq more.within))).mono ?_,
    out,fun i hi => (mt i hi).trans (low i hi)⟩
  unfold initTime
  omega

theorem initialize_spec (pos : ∀ i, 0 < a.x i) (hr : 0 < r)
    (zero : s.regs 0 = .inl 0) (data : OutputsSlice s.mem 0 (Refinement.enc.encode a))
    (count : s.mem (cache a) = .inl r) (tape : Loaded (arena a r) supply s)
    (wide : r < 2^w) (fit : (arena a r).high < 2^w) :
    let x := arena a r
    let z := Elim.setup a.G a.x pos r hr
    ∃ t, ExecWithin w initializeRows s t (initTime a.n a.m r) ∧
      State x supply (Elim.active a.n) Fin.succ z ∅ z.edges t ∧
      (∀ i, i < x.pool → t.mem i = s.mem i) :=
  initialize_nonneg_spec (fun i => (pos i).le) hr zero data count tape wide fit

def construct : Block := .seq initializeRows loop

def pathTime (n m r : ℕ) (z : Store (n+1)) :=
  initTime n m r + 38*((m+n)*r) + loopTime n z

theorem construct_nonneg_spec (nn : ∀ i, 0 ≤ a.x i) (hr : 0 < r)
    (zero : s.regs 0 = .inl 0) (data : OutputsSlice s.mem 0 (Refinement.enc.encode a))
    (count : s.mem (cache a) = .inl r) (tape : Loaded (arena a r) supply s)
    (wide : r < 2^w) (fit : (arena a r).high < 2^w) :
    let x := arena a r
    let z := outcomeNonneg a.G a.x nn hr supply
    ∃ t, ExecWithin w construct s t (pathTime a.n a.m r z) ∧ Header x t ∧
      Packed ∅ z x.factor ((a.n+1)*((a.m+a.n)*r)) t ∧ z.draws ≤ (a.n+1)*((a.m+a.n)*r) ∧
      (∀ j, j < x.pool → t.mem j = s.mem j) := by
  let x := arena a r
  let A := Schur.grounded a.G a.x nn
  let L := Elim.split A r hr
  have cap : L.length ≤ (a.m+a.n)*r := split_size A r hr
  obtain ⟨u,init,h,mem⟩ := initialize_nonneg_spec nn hr zero data count tape wide fit
  obtain ⟨t,b,run,head,out,sz,low,pay⟩ := loop_spec h (Nat.le_succ a.n) cap fit
  refine ⟨_,(init.seq run).mono ?_,head,out,sz,fun j hj => (low _ hj).trans (mem _ hj)⟩
  · have p : potential L (Elim.active a.n) ≤ 2*L.length := handshake L _
    change b+credit (initial L) ≤ 19*potential L (Elim.active a.n)+
      loopTime a.n (outcomeNonneg a.G a.x nn hr supply) at pay
    unfold pathTime
    omega

theorem construct_spec (pos : ∀ i, 0 < a.x i) (hr : 0 < r)
    (zero : s.regs 0 = .inl 0) (data : OutputsSlice s.mem 0 (Refinement.enc.encode a))
    (count : s.mem (cache a) = .inl r) (tape : Loaded (arena a r) supply s)
    (wide : r < 2^w) (fit : (arena a r).high < 2^w) :
    let x := arena a r
    let z := outcome a.G a.x pos hr supply
    ∃ t, ExecWithin w construct s t (pathTime a.n a.m r z) ∧ Header x t ∧
      Packed ∅ z x.factor ((a.n+1)*((a.m+a.n)*r)) t ∧ z.draws ≤ (a.n+1)*((a.m+a.n)*r) ∧
      (∀ j, j < x.pool → t.mem j = s.mem j) :=
  construct_nonneg_spec (fun i => (pos i).le) hr zero data count tape wide fit

end
end GraphAlgorithms.Elim.Incidence.Machine

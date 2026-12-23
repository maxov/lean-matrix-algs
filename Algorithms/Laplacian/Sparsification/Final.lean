import Algorithms.Laplacian.Sparsification.Theory.Success
import Algorithms.Laplacian.Sparsification.Finish
import Algorithms.Laplacian.Resistance.Solve
import Algorithms.Laplacian.Resistance.Parameters

/-! Online final sampling. Once scoring has finished, reuse the entire
factor region for tickets, cumulative keys, selected indices and output. -/
noncomputable section
namespace GraphAlgorithms.Graph.Sparsification.Machine
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic MatrixAlgorithms
open RAMLib RAMLib.Algebraic RAMLib.Online GraphAlgorithms.Elim.Accelerated Resistance
variable {n m k r K w a : ℕ} {s z : BatchState} {G : Graph n m} {A : Dense.Mat r n}

def firstTicket (a m : ℕ) := a+1+m

def bound (a m k : ℕ) := output m k (firstTicket a m) + COO.width k

abbrev scratch := Registers.initial (by decide : 9 ≤ 32)

def consume (a m k K : ℕ) : BatchCode :=
  .seq (.op (.const 21 (.word k))) <|
  .seq (.op (.const 22 (.word (2^drawBits m k K)))) <|
  .seq (.op (.const 23 (.word (firstTicket a m))))
    (Registers.rename (Registers.initial (by decide : 24 ≤ 32)) finish)

theorem consume_spec {x : Tickets m k K} (src : Scored G A a w s)
    (written : WordTable.Written scratch (firstTicket a m) x s z)
    (gap : COO.width m < a) (fit : n < 2^w) (wide : 2^drawBits m k K < 2^w)
    (room : bound a m k < 2^w) (hm : 0 < m) (pos : 0 < ∑ e, score G.inUnits A e) :
    ∃ t, ExecWithin w (consume a m k K) z t (3+finishTime m k) ∧
      slice 21 Edges.graphEnc w ⟨n,k,selected G A hm x⟩ t ∧
      t.regs 21 = .inl (output m k (firstTicket a m)) := by
  let q := firstTicket a m
  let R := 2^drawBits m k K
  let u := ((z.set 21 (.inl k)).set 22 (.inl R)).set 23 (.inl q)
  unfold bound output at room
  have base : z.regs 20 = .inl a := (written.regs 20 (by decide)).trans src.base
  obtain ⟨p,ptr,_,_,data,_⟩ := src.values
  have eq : a = p := Sum.inl.inj (src.base.symm.trans ptr)
  subst p
  have graph : OutputsSlice (low u).mem 0 (scaledInput G) := by
    refine Record.keepSlice src.scaled ?_
    intro j _ hj
    rw [scaledInput,unit_length] at hj
    exact written.frame j (.inl (by unfold firstTicket; omega))
  have scores : OutputsSlice (low u).mem a (vectorEnc.encode (List.ofFn (score G.inUnits A))) := by
    refine Record.keepSlice data ?_
    intro j _ hj
    rw [vector_length] at hj
    exact written.frame j (.inl (by unfold firstTicket; omega))
  obtain ⟨d,go,⟨ptr,addr,hp,end',cells,ok⟩,position,_⟩ := finish_spec (s := low u) (G := G)
    base (k := k) rfl (R := R) rfl (q := q) rfl graph scores x written.cells
    hm (score_nn _ _) pos gap le_rfl fit wide room
  obtain ⟨t,invoke,view,_⟩ := Registers.invokeWithin (x := u) (by decide : 24 ≤ 32) go
  subst d
  refine ⟨t,?_,⟨ptr,addr,hp,end',cells,ok⟩,position⟩
  rw [show 3+finishTime m k = 1+(1+(1+finishTime m k)) by omega]
  exact (exec_word (by omega : k < 2^w)).within.seq <| (exec_word wide).within.seq <|
    (exec_word (by unfold q; omega : q < 2^w)).within.seq invoke

def finalStage (a m k K : ℕ) : Flat.Block 32 :=
  .seq (WordTable.generate scratch (firstTicket a m) k (drawBits m k K))
    (.cpu (consume a m k K))

def stageTime (m k K : ℕ) :=
  9*m + k*(10*Nat.clog 2 m + 16*drawBits m k K + 60) + 71

def Sampled (G : Graph n m) (B : Graph n k) :=
  ∃ (p : Vec m) (nn : ∀ e, 0 ≤ p e) (x : Fin k → Fin m), B = sample G p nn x

open Flat in
theorem finalStage_spec {pc H T : ℕ} {program : Flat.Program 32}
    {v : Score (Exit 32)} {ε : ℝ} {two : 2^1 < 2^w}
    (place : Placed (Source.coin w two) program pc (finalStage a m k K))
    (src : Scored G A a w s) (timed : v.deadline = true)
    (gap : COO.width m < a) (fit : n < 2^w) (wide : 2^drawBits m k K < 2^w)
    (room : bound a m k < 2^w)
    (done : ∀ t (B : Graph n k), Sampled G B → G.Sparsifies B k ε →
      slice 21 Edges.graphEnc w ⟨n,k,B⟩ t → t.regs 21 = .inl (output m k (firstTicket a m)) →
      Bound (step (Source.coin w two) program) v (pc+(finalStage a m k K).size,t) H T 0) :
    Bound (step (Source.coin w two) program) v (pc,s) H (stageTime m k K + T)
      (finiteDraws G A k K ε) := by
  have fit' : firstTicket a m+k < 2^w := by unfold bound output at room; omega
  rw [← draw_risk]
  have run := WordTable.generate_spec (v := v) (H := H) (T := 3+finishTime m k+T)
    place.left fit' wide (fun x => Random.miss (ValidDraws G A x ε)) (by
      intro x z written
      by_cases hx : ValidDraws G A x ε
      · rw [Random.miss,ite_eq_left hx]
        obtain ⟨pos,hm,ok⟩ := hx
        obtain ⟨t,go,res,addr⟩ := consume_spec src written gap fit wide room hm pos
        refine (Bound.cpu place.right go ?_).deadline timed
        simpa only [finalStage,Flat.Block.size,Nat.add_assoc] using done t _ ⟨_,_,_,rfl⟩ ok res addr
      rw [Random.miss,ite_eq_right hx]
      exact Bound.late timed)
  apply (run.deadline timed).mono le_rfl _ le_rfl
  change 5+((3+((9+4+3)*drawBits m k K+2)+3+2)*k+2)+(3+finishTime m k+T) ≤ _
  unfold stageTime finishTime
  apply le_of_eq
  ring

open RAMLib.Parameters
variable {α : Type} {p : ℕ} {E : Context α p} {N M U P J Y : α → ℕ}

theorem probes_word (hm : Word E M) (hk : Word E P) :
    Word E (fun x => probes (M x) (P x)) := by
  unfold probes rows Elim.levels
  parameter_arith

theorem draws_word (hn : Word E N) (hm : Word E M) (hk : Word E P) (hy : Word E Y) :
    Word E (fun x => draws (N x) (M x) (P x) (Y x)) := by
  unfold draws Elim.levels
  parameter_arith

theorem firstTicket_word (ha : Word E U) (hm : Word E M) :
    Word E (fun x => firstTicket (U x) (M x)) := by
  unfold firstTicket
  parameter_arith

theorem finalStage_uniform (ha : Word E U) (hm : Word E M) (hj : Word E J) (hk : Word E P) :
    Parameters.Uniform E (fun x => finalStage (U x) (M x) (J x) (P x)) := by
  have size : Word E (fun x => 2*M x*J x*P x) := by parameter_arith
  have prec : Word E (fun x => drawBits (M x) (J x) (P x)) := by
    unfold drawBits
    parameter_arith
  have base := firstTicket_word ha hm
  have radix := prec.pow_two size.poly.clog
  exact .seq (.generate _ base hj prec)
    (.cpu (.seq (.word _ hj) (.seq (.word _ radix) (.seq (.word _ base) (.fixed _)))))

end GraphAlgorithms.Graph.Sparsification.Machine

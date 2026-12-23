import Applications.Cut.Uniform.Family.Code

/-! The branch selected by the stored scale is exactly the verified
hierarchy code followed by the first request in the shared workspace. -/
noncomputable section
namespace UniformCut.RAM.Family
open GraphAlgorithms MatrixAlgorithms SparseTests Routing.Partitions Work RAMLib RAMLib.Registers
open RAMLib.Online RAMLib.Online.Flat GraphAlgorithms.Congestion.Network
variable {n m : ℕ} {H : Congestion.Network (Fin n) (Fin m)}
local notation "N" => Fintype.card (Fin n)
local notation "M" => Fintype.card (Fin m)
local notation "E" => (Finset.univ : Finset (Fin m))
local notation "B" => H.autoBits
local notation "P" => base n m
local notation "W" => width n m

theorem rows_eq (pos : ∀ e, 0 < H.cap e) : rows n m (B) = H.hierarchyBase := by
  rw [rows,← H.live_all pos,H.compiler_rows]

theorem scratch_eq (pos : ∀ e, 0 < H.cap e) :
    scratch n m (B) = Hierarchy.scratch H := by
  rw [scratch,rows_eq pos]
  rfl

theorem space_fit (pos : ∀ e, 0 < H.cap e) (le : B ≤ largest n) :
    Hierarchy.bufferEnd H ≤ P ∧ H.reserved ≤ P := by
  have low : space n m (B) ≤ P := (Finset.le_sup (f := space n m)
    (show (B) ∈ scales n from Finset.mem_range.mpr (Nat.lt_succ_of_le le))).trans (le_max_right ..)
  rw [space,scratch_eq pos,← H.live_all pos,H.compiler_storage] at low
  exact max_le_iff.mp low

theorem installAt_eq (p : ℕ) (pos : ∀ e, 0 < H.cap e) :
    installAt n m (B) p = .seq (finishUsing H.approximatorCode) (Hierarchy.finishAt H p) := by
  unfold installAt
  rw [scratch_eq pos,rows_eq pos,← H.live_all pos,H.compiler_builder]
  rfl

theorem install_eq (pos : ∀ e, 0 < H.cap e) :
    install n m (B) = .seq (finishUsing H.approximatorCode) (Hierarchy.finishAt H (P)) :=
  installAt_eq _ pos

def installTime (H : Congestion.Network (Fin n) (Fin m)) :=
  finishCost (Fintype.card (Fin n)) (Fintype.card ↥(live H.cap)) H.autoBits
    (approximatorRate H.autoBits) + Hierarchy.finishTime (Fintype.card (Fin n)) (Fintype.card (Fin m)) (H.autoBits+1)

variable {G : GraphAlgorithms.Graph n m} {t : ℝ} {F : Sides.Side ℝ (List.finRange n)}
    {cert : Clipping.Certificate (List.finRange n) (List.finRange m) G.src G.dst G.weight t F}
    {edges : ∀ e, G.src e ≠ G.dst e} {hn : 2 ≤ n}
    {conn : Network.Connected (List.finRange m) G.src G.dst}

theorem installAt_spec {p w : ℕ} (edges : ∀ e, G.src e ≠ G.dst e) (hn : 2 ≤ n)
    (pos : ∀ e, 0 < G.weight e) (conn : Network.Connected (List.finRange m) G.src G.dst)
    {z : Data 25} {a : D} (data : Prepared G p cert a) :
    P ≤ p → savedEnd p n m < 2^w → largest n+2 < 2^w → ticketWidth N ≤ w →
    let H := roundedNetwork G.src G.dst cert
    H.autoBits ≤ largest n → Numerical.Board.reserve N M (H.autoBits+1) p < 2^w →
    H.WithScale a.mem z →
    ∃ u, Cslib.GenericRAM.ExecWithin w (installAt n m H.autoBits p) z u (installTime H) ∧
      ∃ loss, Hierarchy.ResultAt G cert edges hn conn p w (u.regs 8,u) loss := by
  intro base_le room scale wide H le reserved raw
  have positive : ∀ e, 0 < H.cap e := fun e => zero_lt_one.trans_le
    (by change (1:ℝ) ≤ Rates.natR (Routing.integerCapacity _ _ _ _ e)
        unfold Rates.natR
        exact_mod_cast (Routing.integer_range cert e).1)
  obtain ⟨free,keep⟩ := space_fit positive le
  have top : H.approximatorLimit < 2^w := by
    have bound : H.approximatorLimit ≤ P := (le_max_left ..).trans keep
    unfold savedEnd at room
    omega
  obtain ⟨d,run,ok,mem⟩ := raw.build top
  have enough : H.autoBits+1+1 < 2^w := (Nat.add_le_add_right le 2).trans_lt scale
  obtain ⟨u,go,_,loss,result,_⟩ := Hierarchy.finishAt_spec G cert edges hn conn pos data
    (free.trans base_le) (keep.trans base_le) room enough wide reserved ok mem
  rw [installAt_eq p positive]
  exact ⟨_,run.seq go,loss,result⟩

theorem install_spec (edges : ∀ e, G.src e ≠ G.dst e) (hn : 2 ≤ n)
    (pos : ∀ e, 0 < G.weight e) (conn : Network.Connected (List.finRange m) G.src G.dst)
    {z : Data 25} {a : D} (data : Prepared G (P) cert a) :
    let H := roundedNetwork G.src G.dst cert
    H.autoBits ≤ largest n → H.WithScale a.mem z →
    ∃ u, Cslib.GenericRAM.ExecWithin (W) (install n m H.autoBits) z u (installTime H) ∧
      ∃ loss, Hierarchy.ResultAt G cert edges hn conn (P) (W) (u.regs 8,u) loss := by
  intro H le raw
  exact installAt_spec edges hn pos conn data le_rfl (saved_fit ..) (scale_fit ..)
    (le_max_left ..) le (required_fit n m le).2 raw

end UniformCut.RAM.Family

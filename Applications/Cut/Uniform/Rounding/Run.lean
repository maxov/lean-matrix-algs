import Applications.Cut.Uniform.Rounding.Preprocess

/-! Standalone preprocessing uses a linear workspace computed from the
two dimensions in the original graph. The assembled program halts with
the rounded graph at zero, retaining the side and both unrounded inputs. -/
noncomputable section
namespace UniformCut.RAM
open GraphAlgorithms MatrixAlgorithms RAMLib RAMLib.Algebraic
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic
variable {n m w : ℕ} (G : GraphAlgorithms.Graph n m)
local notation "vs" => List.finRange n
local notation "es" => List.finRange m

def savedBase (n m : ℕ) := COO.width m + COO.width m + COO.width m + n

def allocateInput : Block :=
  .seq Edges.locateGraph <| .seq (.op (.alu .wordAdd 21 ![12,12])) <|
  .seq (.op (.alu .wordAdd 21 ![21,12])) (.op (.alu .wordAdd 21 ![21,17]))

def preprocess : Block := .seq allocateInput preprocessAt

theorem preprocess_run (hn : 2 ≤ n) (edges : ∀ e, G.src e ≠ G.dst e)
    (pos : ∀ e, 0 < G.weight e) (conn : Network.Connected es G.src G.dst) (density : m ≤ n^2)
    (width : Cslib.WordRAM.logWidth 10 (n+m+1) ≤ w) :
    InputFits w G.network.rawCells ∧
    ∃ (t : ℝ) (F : Sides.Side ℝ vs) (cert : Clipping.Certificate vs es G.src G.dst G.weight t F)
      (d : D) (j : ℕ),
      Runs (M := real) w (preprocess.program 0) (.initList (.inl 0) G.network.rawCells)
        ⟨preprocess.size,d⟩ j ∧ Prepared G (savedBase n m) cert d ∧
      ExecutesSlice (M := real) w (preprocess.program 0) (.initList (.inl 0) G.network.rawCells)
        (Work.roundedNetwork G.src G.dst cert).rawCells (j+1) ∧
      j+1 ≤ 15+512*(n+m)*Work.bits n := by
  have fit : Cslib.WordRAM.logWidth 8 (n+m+1) ≤ w := by
    unfold Cslib.WordRAM.logWidth at *
    omega
  have bound := (space_of_width fit).2
  have safe : COO.width m + Kruskal.space n m ≤ savedBase n m := by
    unfold savedBase Kruskal.space COO.width COO.height COO.weights COO.columns
    omega
  have room : savedEnd (savedBase n m) n m < 2^w := by
    unfold savedEnd savedBase COO.width COO.height COO.weights COO.columns
    omega
  have wm : COO.width (Fintype.card (Fin m)) < 2^w := by
    rw [Fintype.card_fin]
    unfold savedEnd at room
    omega
  have wn : Fintype.card (Fin n) < 2^w := by rw [Fintype.card_fin]; omega
  have code : preprocess.size < 2^w := lt_of_lt_of_le (by decide : preprocess.size < 2^10)
    (Nat.pow_le_pow_right (by decide) (by unfold Cslib.WordRAM.logWidth at width; omega))
  let s := initial G.network.rawCells
  obtain ⟨a,start,h,num,_,mem⟩ := Edges.locateGraph_spec (s := s) (G := G.network.indexed)
    rfl (initial_slice _) wn wm
  have addr := h.w
  rw [Fintype.card_fin] at addr num
  let p := COO.width m
  have free : p+p+p+n < 2^w := by unfold p; unfold savedEnd savedBase at room; omega
  have setup : ∃ b, Exec w allocateInput s b 14 ∧ b.regs 21 = .inl (savedBase n m) ∧
      b.regs 0 = .inl 0 ∧ b.mem = s.mem := by
    unfold allocateInput
    exact ⟨_,thenDo 3 start <| thenDo 2 (exec_wordAdd addr addr (by omega : p+p < 2^w)) <|
      thenDo 1 (exec_wordAdd rfl (by exact addr) (by omega : p+p+p < 2^w))
        (exec_wordAdd rfl (by exact num) free),rfl,h.zero,mem⟩
  obtain ⟨b,init,dest,z,eq⟩ := setup
  obtain ⟨t,F,cert,call⟩ := preprocessAt_spec G hn edges pos conn density
  obtain ⟨d,⟨k,le,body⟩,out,_⟩ := call z dest
    (by rw [eq]; exact initial_slice _) safe room
  have run : Exec w preprocess s d (14+k) := init.seq body
  have valid := Edges.graph_fits (Work.roundedNetwork G.src G.dst cert).indexed wn wm.le
  have time := preprocessTime_le hn density
  exact ⟨Edges.graph_fits G.network.indexed wn wm.le,t,F,cert,d,14+k,
    run.runs_program 0 (fun _ hi => decide_eq_true (hi.trans_lt code)),out,
    executesSlice_program run 0 code out.zero (Nat.two_pow_pos w)
      (by rw [zero_add]; exact valid.1) out.rounded valid.2,by omega⟩

end UniformCut.RAM

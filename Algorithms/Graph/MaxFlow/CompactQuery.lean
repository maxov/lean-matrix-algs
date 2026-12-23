import Algorithms.Graph.MaxFlow.Saddle
import Algorithms.Matrix.Workspace.Window
import Algorithms.Matrix.Workspace.CopySparse
import Algorithms.Matrix.Workspace.Nested

/-! Execute the entire saddle iteration inside page zero of the
balance solver. The nested workspace reads two immutable operators and
the new offset, and returns both iterates with the caller bank restored. -/
noncomputable section
namespace GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Compact
open MatrixAlgorithms MatrixAlgorithms.Workspace RAMLib.BoxSimplex.Pages LevelOrder
open Cslib.GenericRAM Cslib.GenericRAM.Algebraic RAMLib
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
  {G : Network V E} {ps : List (V → V)} {s t : V} {q : ℝ} {a b w T L Y : ℕ}
  {x d : Machine}
local notation "R" => Fintype.card E
local notation "D" => Fintype.card (Signed ps)
local notation "Z" => Fintype.card (BoxSimplex.Slot E ps)
local notation "N" => iterations T Y D
local notation "P" => RAMLib.BoxSimplex.squarings L N

def args (a r c z m n : ℕ) : ℕ → Cell
  | 34 => .inl r
  | 35 => .inl c
  | 36 => .inl m
  | 37 => .inr n
  | 38 => .inr 1
  | 39 => .inr 0
  | 40 => .inl (base a 6)
  | 41 => .inl (base a 7)
  | 42 => .inl (COO.height z)
  | 43 => .inl (base a 21)
  | 44 => .inl z
  | _ => .inl 0

structure Fit (w a b r c z m : ℕ) : Prop where
  nested : 32*b ≤ a
  rows : r < b
  cols : c < b
  size : COO.height z < b
  count : m < 2^w

theorem Fit.valid {r c z m : ℕ} (h : Fit w a b r c z m) (ok : Workspace.Ready w a x)
    (n : ℕ) (j : ℕ) (_ : 34 ≤ j) (_ : j < 64) :
    admissible w (args a r c z m n j) = true := by
  obtain ⟨nested,rows,cols,size,count⟩ := h
  have := ok.fit
  have : z < b := by unfold COO.height at size; omega
  have := ok.room 6
  have := ok.room 7
  have := ok.room 21
  unfold args
  split <;> first | rfl | exact decide_eq_true (by omega)

structure Source (G : Network V E) (ps : List (V → V)) (T L Y w a b : ℕ) (x : Machine) : Prop where
  ready : Workspace.Ready w a x
  fit : Fit w a b (Fintype.card E) (Fintype.card (Signed ps)) (Fintype.card (BoxSimplex.Slot E ps))
    (RAMLib.BoxSimplex.squarings L (iterations T Y (Fintype.card (Signed ps))))
  first : SparsePage a x 6 (orderedTable G ps false)
  second : SparsePage a x 7 (orderedTable G ps true)
  bank : Packed a x 8 (List.ofFn (registers b (args a (Fintype.card E) (Fintype.card (Signed ps))
    (Fintype.card (BoxSimplex.Slot E ps)) (RAMLib.BoxSimplex.squarings L
      (iterations T Y (Fintype.card (Signed ps)))) (iterations T Y (Fintype.card (Signed ps))))))

def prepare : Workspace.Program :=
  .seq (copyFrom 42 40 0) <| .seq (copyFrom 42 41 1) <|
    .seq (fill 34 39 (xp 0)) (copyFrom 35 43 (yp 0))

def setupTime (r c z : ℕ) := 28+14*COO.height z+4*r+7*c

theorem Source.prepare_spec (h : Source G ps T L Y w a b x)
    (bias : Stored a x 21 (signedVector (offset G (tests ps) s t q)))
    (ready : Workspace.Ready w b d) (reg : get d = registers b (args a R D Z P N))
    (mem : ∀ j, 64 ≤ j → d.mem j = x.mem j) :
    ∃ e, ExecWithin w prepare d e (setupTime R D Z) ∧
      Query G ps s t q T L Y w b e ∧ Before b d e 0 := by
  have len : get d 42 = .inl (COO.height Z) := by rw [reg]; rfl
  have row : get d 34 = .inl R := by rw [reg]; rfl
  have col : get d 35 = .inl D := by rw [reg]; rfl
  have zero : get d 39 = .inr 0 := by rw [reg]; rfl
  obtain ⟨nested,rows,cols,size,_⟩ := h.fit
  have far (i : Page) (hi : 1 ≤ i) : 64+32*b ≤ base a i := by
    apply le_trans _ (base_mono a hi)
    simp [base,nested]
  have outside (e : Machine) (f : Before b d e 0) (i : Page) (hi : 1 ≤ i)
      (k : ℕ) (hk : base a i ≤ k) : e.mem k = x.mem k :=
    (f.high _ ((far i hi).trans hk)).trans (mem _ ((Nat.le_add_right _ _).trans hk))
  obtain ⟨r,pass,left,f⟩ := copySparse_spec (j := 0) (q := 40) ready len
    (by rw [reg]; rfl) h.first (fun k hk => mem k ((Nat.le_add_right _ _).trans hk))
    rows cols size (h.ready.room 6) (by simp [base])
  have fr := f.before le_rfl
  have safe : base b 1 ≤ base a 7 := by
    apply le_trans _ (far 7 (by decide))
    simp [base]; omega
  obtain ⟨c,pass',right,g⟩ := copySparse_spec (j := 1) (q := 41) (f.ready ready)
    ((congrFun f.regs _).trans len) (by rw [f.regs,reg]; rfl) h.second
    (outside r fr 7 (by decide)) rows cols size (h.ready.room 7) safe
  have fg := fr.thenWrite g (by decide)
  obtain ⟨l,clear,lin,m⟩ := fill_spec (fg.ready ready) ((congrFun fg.regs _).trans row)
    ((congrFun fg.regs _).trans zero) rows (xp 0)
  have fm := fg.thenWrite m (by decide)
  have room := h.ready.room 21
  have := bias.size
  obtain ⟨e,load,data,n⟩ := copyFrom_spec (j := yp 0) (q := 43)
    (x := signedVector (offset G (tests ps) s t q)) (fm.ready ready)
    ((congrFun fm.regs _).trans col) (by rw [fm.regs,reg]; rfl : get l 43 = .inl (base a 21))
    (fun j => (outside l fm 21 (by decide) _ (Nat.le_add_right ..)).trans (bias.data j))
    cols (by omega) (Or.inr (by
      apply le_trans _ (far 21 (by decide))
      change 64+3*b ≤ 64+32*b; omega))
  have fe := fm.thenWrite n (by decide)
  refine ⟨_,(pass.seq (pass'.seq (clear.seq load))).mono (by unfold setupTime Signed; omega),
    ⟨fe.ready ready,(congrFun fe.regs _).trans row,(congrFun fe.regs _).trans col,
      by rw [fe.regs,reg]; rfl,by rw [fe.regs,reg]; rfl,by rw [fe.regs,reg]; rfl,
      (congrFun fe.regs _).trans zero,?_,n.vector lin (by decide),data⟩,fe⟩
  rintro (_|_)
  · exact left.keep fun x => n.packed (m.packed (g.packed x (by decide)) (by decide)) (by decide)
  exact right.keep fun x => n.packed (m.packed x (by decide)) (by decide)

def run : Workspace.Program := Nested.call 8 (.seq prepare program)

def timeBound (r c z m n : ℕ) := 260+(setupTime r c z+time r c z m n+130)
def spaceBound (r c z m b : ℕ) := 260+(setupTime r c z+space r c z m b+130)

theorem Source.solve (h : Source G ps T L Y w a b x)
    (bias : Stored a x 21 (signedVector (offset G (tests ps) s t q))) :
    let p := acceleratedQuery G (tests ps) s t T L Y q
    ∃ e, Clock.Checked w run x e (timeBound R D Z P N) (spaceBound R D Z P b) ∧
      Output ps b e ⟨p.1,p.2⟩ ∧ get e = get x ∧
      ∀ j, base a 1 ≤ j → e.mem j = x.mem j := by
  intro p
  have inner : Nested.Inner w a b x 8 (args a R D Z P N) :=
    ⟨h.ready,h.fit.nested,h.bank,h.fit.valid h.ready _⟩
  let post (mem : ℕ → Cell) := ∃ e : Machine, e.mem = mem ∧ Output ps b e ⟨p.1,p.2⟩
  obtain ⟨e,go,⟨v,eq,out⟩,regs,frame⟩ := inner.call_spec (body := .seq prepare program)
    (n := setupTime R D Z+time R D Z P N) (B := setupTime R D Z+space R D Z P b) post (by
      intro d ready reg old
      obtain ⟨l,prep,query,f⟩ := h.prepare_spec bias ready reg old
      obtain ⟨u,solve,ans,_,k⟩ := query.solve
      rw [← records (E := E) ps] at solve
      refine ⟨_,solve.prepend prep,⟨_,rfl,ans⟩,?_,fun j hj => (k.high j hj).trans (f.high j hj)⟩
      intro j hj
      exact (k.mem j (hj.trans_le (Nat.le_add_right ..))).trans
        (f.mem j (hj.trans_le (Nat.le_add_right ..))))
  exact ⟨_,go,⟨⟨out.x.size,fun j => (congrFun eq.symm _).trans (out.x.data j)⟩,
    ⟨out.y.size,fun j => (congrFun eq.symm _).trans (out.y.data j)⟩⟩,regs,frame⟩

end GraphAlgorithms.Congestion.Network.MaxFlow.BoxSimplex.Compact

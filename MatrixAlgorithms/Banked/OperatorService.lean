import MatrixAlgorithms.Banked.Operator

namespace RealRAM.Operator
noncomputable section
variable {F : Family} (A : Operator F 0)

structure Datum (F : Family) where
  r : ℕ
  c : ℕ
  a : F r c

def problem : Problem where
  Data := Datum F
  Query d := Vec d.c
  Output d := Vec d.r
  admissible _ := True
  valid _ _ := True
  correct d x y := y = A.action d.a x

def raw : Layout (Datum F) where
  holds d s := s.nat 0 0 = d.r ∧ s.nat 0 1 = d.c ∧ A.storage.cells d.a s.nat (s.scalar 0)
  total d := by
    obtain ⟨m,v,h⟩ := A.storage.total d.a
    exact ⟨⟨m,fun _ => v⟩,h⟩
  unique := by
    rintro ⟨r,c,a⟩ ⟨l,k,b⟩ s ⟨hr,hc,ha⟩ ⟨hl,hk,hb⟩
    have e : r = l := hr.symm.trans hl
    have f : c = k := hc.symm.trans hk
    subst l k
    rw [A.storage.unique a b _ _ ha hb]

def buffer (b n : ℕ) : Layout (Vec n) where
  holds := Holds b
  total x := ⟨⟨0,fun _ => pad x⟩,pad_val _⟩
  unique := Holds.unique

def service : Service A.problem false where
  input := A.raw
  ready := A.raw.holds
  request d := buffer 1 d.c
  result d := buffer 3 d.r
  build := .skip
  query := A.code 1 3
  setupTime _ := 0
  queryTime d q := A.cost d.a q
  total := by
    intro d _ q _
    obtain ⟨m,v,h⟩ := A.storage.total d.a
    exact ⟨⟨m,fun b => if b = 0 then v else pad q⟩,h,pad_val q⟩
  setup _ _ _ _ := Hoare.skip _
  run := by
    rintro d _ q _ s ⟨⟨hr,hc,m⟩,x⟩
    obtain ⟨⟨f,y⟩,tm⟩ := A.call (src := 1) (dst := 3) d.a q s (by decide) (by decide)
      hr hc m x s rfl
    exact ⟨⟨⟨(congrFun (congrFun f.nat 0) 0).trans hr,
      (congrFun (congrFun f.nat 0) 1).trans hc,
      by rw [f.nat,f.scalar 0 (by decide)]; exact m⟩,_,rfl,y⟩,tm⟩

def reusable : Reusable A.service where
  requestBanks := scalarBank 1
  responseBanks := scalarBank 3
  persistent b := match b with | .nat _ => True | .scalar i => i = 0
  scratch _ := False
  prepare _ _ := fun _ h => ⟨h,le_rfl⟩
  replace := by
    rintro a s t ⟨hr,hc,h⟩ f
    have hn : t.nat = s.nat := funext fun i => f.nat i (by simp [scalarBank])
    change t.nat 0 0 = _ ∧ t.nat 0 1 = _ ∧ A.storage.cells _ _ _
    rw [hn,f.scalar 0 (by simp [scalarBank])]
    exact ⟨hr,hc,h⟩
  put := by
    intro d q s _ _
    refine ⟨{s with scalar := Function.update s.scalar 1 (pad q)},
      ⟨fun _ _ => rfl,fun i hi => Function.update_of_ne (fun h => hi (congrArg Bank.scalar h)) _ _⟩,?_⟩
    intro i
    simp [Function.update]
  effects := by
    rintro b (h|h)
    · exact False.elim h
    exact Or.inr (Or.inr (A.writes 1 3 b h))

/-- Use the answer as the next request. Moving it costs a full vector
copy. The independent live vector in bank 2 survives both calls. -/
def twice := A.service.build ;; A.service.query ;;
  tabulate (.load 0 (.lit 0)) 1 (.load 3 (.index 0)) ;; A.service.query

theorem twoQueries {n : ℕ} (a : F n n) (x y : Vec n) :
    Hoare A.twice
      (fun s => A.raw.holds ⟨n,n,a⟩ s ∧ Holds 1 x s ∧ Holds 2 y s)
      (fun t => A.raw.holds ⟨n,n,a⟩ t ∧ Holds 1 (A.action a x) t ∧ Holds 2 y t ∧
        Holds 3 (A.action a (A.action a x)) t)
      (0 + (A.cost a x + (3 + n*6 + A.cost a (A.action a x)))) := by
  unfold twice
  refine Hoare.seq (p := A.service.build) (a := 0) (Q := fun s => A.raw.holds ⟨n,n,a⟩ s ∧ Holds 1 x s ∧ Holds 2 y s) (fun _ h => ⟨h,le_rfl⟩) ?_
  apply liftHoare
  rintro s ⟨⟨hr,hc,m⟩,v,u⟩
  apply (A.call (src := 1) (dst := 3) a x s (by decide) (by decide) hr hc m v).bind
  rintro t ⟨f,z⟩
  apply (tabulate_spec (ext := false) emptyEnv t (.load 0 (.lit 0)) 1 (.load 3 (.index 0))
    (A.action a x) ((congrFun (congrFun f.nat 0) 0).trans hr)
    (fun i _ g e => (g.cell i e 3).trans (z i))).bind
  rintro l ⟨g,q⟩
  apply (A.call (src := 1) (dst := 3) a (A.action a x) l (by decide) (by decide)
    (by rw [g.nat,f.nat,hr]) (by rw [g.nat,f.nat,hc])
    (by rw [g.nat,f.nat,g.scalar 0 (by decide),f.scalar 0 (by decide)]; exact m) q).post
  rintro p ⟨h,out⟩
  refine ⟨?_, h.keep (by decide) q,
    h.keep (by decide) (g.keep (by decide) (f.keep (by decide) u)),out⟩
  change p.nat 0 0 = n ∧ p.nat 0 1 = n ∧ A.storage.cells a p.nat (p.scalar 0)
  rw [h.nat,g.nat,f.nat,h.scalar 0 (by decide),g.scalar 0 (by decide),f.scalar 0 (by decide)]
  exact ⟨hr,hc,m⟩

end
end RealRAM.Operator

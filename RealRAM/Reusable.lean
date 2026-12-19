import RealRAM.Interfaces

namespace RealRAM
noncomputable section
variable {d : ℕ} {ext : Bool}

def NatExpr.reads : NatExpr d ext → Region
  | .lit _ | .index _ => fun _ => False
  | .load b i => fun a => a = .nat b ∨ i.reads a
  | .add x y | .sub x y | .mul x y | .quot x y _ | .rem x y _ => Region.union x.reads y.reads

def ScalarExpr.reads : ScalarExpr d ext → Region
  | .zero | .one => fun _ => False
  | .cast i => i.reads
  | .load b i => fun a => a = .scalar b ∨ i.reads a
  | .add x y | .sub x y | .mul x y | .div x y | .min x y _ | .max x y _ =>
    Region.union x.reads y.reads

def Test.reads : Test d ext → Region
  | .lt x y | .eq x y => Region.union x.reads y.reads
  | .below x y | .equal x y => Region.union x.reads y.reads

/-- Syntactic load sites, including indices and untaken arms. -/
def Code.reads : {d : ℕ} → Code ext d → Region
  | _, .skip => fun _ => False
  | _, .store _ i x => Region.union i.reads x.reads
  | _, .storeNat _ i x => Region.union i.reads x.reads
  | _, .seq p q => Region.union p.reads q.reads
  | _, .branch t p q => Region.union t.reads (Region.union p.reads q.reads)
  | _, .forRange n p => Region.union n.reads p.reads
  | _, .guardedLoop n t p => Region.union n.reads (Region.union t.reads p.reads)
  | _, .block p => p.reads

variable {P : Problem}

/-- A request may be replaced, and the last response may be discarded.
The client uses the syntactic write sets for preserving other live values. -/
structure Reusable (S : Service P ext) where
  requestBanks : Region
  responseBanks : Region
  persistent : Region
  scratch : Region
  prepare : ∀ a, P.admissible a →
    Hoare S.build (S.input.holds a) (S.ready a) (S.setupTime a)
  replace : ∀ a s t, S.ready a s → Frame requestBanks s t → S.ready a t
  put : ∀ a q s, P.valid a q → S.ready a s →
    ∃ t, Frame requestBanks s t ∧ (S.request a).holds q t
  effects : ∀ b, S.build.writes b ∨ S.query.writes b →
    persistent b ∨ scratch b ∨ responseBanks b

namespace Reusable
variable {S : Service P ext}

/-- One generator and one query, repeated with a snapshotted runtime count.
I may describe a set of histories. The continuation must cover every allowed
response, including any change to the private representation. -/
theorem repeated (R : Reusable S) (a : P.Data) (ha : P.admissible a)
    (gen : Code ext 0) (count : NatExpr 0 ext) (k : ℕ)
    (I : ℕ → Assertion) (G moves Q : ℕ → ℕ) (start : Assertion)
    (raw : ∀ s, start s → S.input.holds a s)
    (init : ∀ s t, start s → Frame S.build.writes s t → S.ready a t →
      count.read emptyEnv t = k ∧ I 0 t)
    (generate : ∀ i, i < k → ∀ s, I i s → S.ready a s →
      Hoare gen (· = s) (fun u => S.ready a u ∧ ∃ q, P.valid a q ∧
        (S.request a).holds q u ∧ S.queryTime a q ≤ Q i ∧
        ∀ y t, P.correct a q y → (S.result a).holds y t → S.ready a t →
          Frame S.query.writes u t → I (i+1) t) (G i + moves i)) :
    Hoare (S.build ;; Code.times count (gen ;; S.query)) start
      (fun t => I k t ∧ S.ready a t)
      (S.setupTime a + (count.cost + 1 + ∑ i ∈ Finset.range k, (G i + moves i + Q i + 2))) := by
  apply liftHoare
  intro s hs
  have prep : Hoare S.build (· = s) (fun t => Frame S.build.writes s t ∧ S.ready a t)
      (S.setupTime a) := by
    rintro _ rfl
    obtain ⟨h,c⟩ := R.prepare a ha _ (raw _ hs)
    exact ⟨⟨S.build.frame _ _,h⟩,c⟩
  apply prep.seq
  apply Hoare.loop count k (fun i t => I i t ∧ S.ready a t) (fun i => G i + moves i + Q i)
  · rintro t ⟨f,h⟩
    exact ⟨(init s t hs f h).1,(init s t hs f h).2,h⟩
  rintro i hi t ⟨h,r⟩
  obtain ⟨⟨u,q,hq,rq,cq,next⟩,cg⟩ := generate i hi t h r t rfl
  obtain ⟨⟨v,y,hy,out⟩,c⟩ := S.run a ha q hq _ ⟨u,rq⟩
  exact ⟨⟨next _ _ hy out v (S.query.frame _ _),v⟩,Nat.add_le_add cg (c.trans cq)⟩

end Reusable
end
end RealRAM

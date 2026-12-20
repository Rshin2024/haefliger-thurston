import NearbyMotion

/-! The base traces require only the three displayed isotopies.
This matters in dimensions where there are other components. -/
noncomputable section
namespace HaefligerThurston.Nearby
open Rapid Shifts Filter Metric Set Topology Local Slots Summation
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def asRule {w : Table (Diff E)} {p : Row → Prop} {D : Set E}
    (r : RuleAt w p D) (B : Box (scale E) E) (e : B.small = arrays D) :
    B.packing.ByRule w w.next p where
  rule := r.rule
  s := r.s
  z := r.z
  ready := fun t => show station r.s (activeVars p r.z t) ∈ B.small from e.symm ▸ r.aux t
  old := r.old
  new := r.new
  outside := r.outside

theorem evolution {b : ℕ} (h : Rewrites E b)
    (B : Box (scale E) E) (e : B.small = arrays (closedBall (0:E) b))
    (l : Word (scale E).K) (hl : val l = 1) : ∃ v : B.Evolution l, Isotopic v.g := by
  obtain ⟨g,u,hg,ha,hb⟩ := source B.preserved l hl
  obtain ⟨r⟩ := h l.length u
  refine ⟨{
    w := r.w
    supportA := e.symm ▸ r.a
    supportB := e.symm ▸ r.b
    prefixes := e.symm ▸ r.prefixes
    g := g
    padA := fun ν j hj => congrArg Prod.fst (r.pad ν j hj)
    padB := fun ν j hj => congrArg Prod.snd (r.pad ν j hj)
    closes := r.closes
    a0 := fun k hk => Eq.trans (tail_eq.mpr ?_) (ha k hk)
    b0 := fun k hk => Eq.trans (tail_eq.mpr ?_) (hb k hk)
    count := r.count
    key := r.key
    bound := r.bound
    rules := fun k hk => asRule (r.rules k hk) B e
  },hg⟩
  · filter_upwards [r.agree] with i hi
    exact congrArg Prod.fst (hi k hk)
  · filter_upwards [r.agree] with i hi
    exact congrArg Prod.snd (hi k hk)


omit [FiniteDimensional ℝ E] in
lemma isotopic_mul {g h : Diff E} (a : Isotopic g) (b : Isotopic h) :
    Isotopic (g*h) := by
  obtain ⟨_,_,k⟩ := a
  obtain ⟨_,_,v⟩ := b
  exact ⟨_,_,k.mul v⟩

theorem traces {b : ℕ} (hn : 2 ≤ Module.finrank ℝ E) (h : Rewrites E b)
    (l : Word (scale E).K) (hl : val l = 1) :
    Nonempty (BaseTrace (Diff E) (motions E) l) := by
  obtain ⟨B,e,hr,ht,hj⟩ := layout hn b
  obtain ⟨v,hv⟩ := evolution h B e l hl
  exact ⟨⟨v.trace.t,⟨B.R,hr,rfl⟩,⟨B.T,ht,rfl⟩,⟨B.J*v.g,isotopic_mul hj hv,rfl⟩⟩⟩

theorem primitive {b : ℕ} (hn : 2 ≤ Module.finrank ℝ E) (h : Rewrites E b)
    {A : Type} [AddCommGroup A] {c : Diff E → Diff E → A} {ε : ℝ} (hc : Law ε c) :
    ∃ f : Diff E → A, ∀ a : ℕ, ∃ m, ∀ x ∈ (scale E).U a m, ∀ y ∈ (scale E).U a m,
      f (x*y) = f x + f y + c x y := by
  obtain ⟨W⟩ := Factor.Concrete.splitting E
  exact ⟨_, W.local_primitive hc.chart (Diff E) (motions E) (traces hn h) (lift_motion hc)⟩

end HaefligerThurston.Nearby

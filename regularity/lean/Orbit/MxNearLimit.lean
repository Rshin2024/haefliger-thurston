import Orbit.MxAe
import Orbit.MxNear
import Orbit.MxActors

/-! # Ties on the support of the limiting distribution

The inequality for the proximity defect is closed under limits.
A common Lipschitz constant for all slots of each actor then shows
that a tie is preserved by that actor, and also by its inverse.
-/

namespace HTOrbit.Mx
open MeasureTheory Filter Metric
open scoped Topology

variable {d : Shape} {G Y : Type} [Group G] [TopologicalSpace Y]
    {a : G →* Maps d} {N : ℕ → ℕ} {marks : ℕ → ℕ → E d → Y}
    {tag : G → G → C(Y,ℝ)}

private theorem actor_near_le (ha : ∀ g, uniformD (a g)) (g : G) :
    ∃ C : ℝ, ∀ (b c : G) (m n k : ℕ) (x : E d),
      1 - near n k (a (g*b) m x) (a (g*c) m x) ≤
        C * (1 - near n k (a b m x) (a c m x)) := by
  obtain ⟨C,hC,hL⟩ := actor_lip (ha g)
  refine ⟨C, ?_⟩
  intro b c m n k x
  rw [map_mul, map_mul]
  exact near_lip n k (a g m) hC (fun u v => (hL m u v).1) _ _

theorem tie_laws_at (ha : ∀ g, uniformD (a g))
    (hb : ∀ b c y, tag b c y ≤ 1)
    (ht : ∀ b c m k x, tag b c (marks m k x) = near (N m) k (a b m x) (a c m x))
    (y : Y) (hy : y ∈ closure {z | ∃ m k x, marks m k x = z}) :
    Equivalence (fun b c => tag b c y = 1) ∧
      ∀ g b c, tag (g*b) (g*c) y = 1 ↔ tag b c y = 1 := by
  have pass (f g : Y → ℝ) (cf : Continuous f) (cg : Continuous g)
      (hp : ∀ m k x, f (marks m k x) ≤ g (marks m k x)) : f y ≤ g y := by
    refine closure_minimal ?_ (isClosed_le cf cg) hy
    rintro _ ⟨m,k,x,rfl⟩
    exact hp m k x
  have htop (b c : G) : tag b c y ≤ 1 := hb b c y
  have hd (b : G) : tag b b y = 1 :=
    le_antisymm (htop _ _) (pass (fun _ => 1) _ continuous_const (tag b b).continuous
      (fun m k x => le_of_eq ((ht b b m k x).trans (near_self _ _ _)).symm))
  have hs (b c : G) : tag b c y ≤ tag c b y :=
    pass _ _ (tag b c).continuous (tag c b).continuous
      (fun m k x => by rw [ht,ht,near_symm])
  have htr (b c e : G) : 1 - tag b e y ≤ (1 - tag b c y) + (1 - tag c e y) :=
    pass (fun z => 1 - tag b e z) (fun z => (1 - tag b c z) + (1 - tag c e z))
      (by fun_prop) (by fun_prop) (by
        intro m k x
        simp only [ht]
        exact near_tri _ _ _ _ _)
  have hleft (g b c : G) (h : tag b c y = 1) : tag (g*b) (g*c) y = 1 := by
    obtain ⟨C,hC⟩ := actor_near_le ha g
    have e : 1 - tag (g*b) (g*c) y ≤ C * (1 - tag b c y) :=
      pass (fun z => 1 - tag (g*b) (g*c) z) (fun z => C * (1 - tag b c z))
        (by fun_prop) (by fun_prop) (by
          intro m k x
          simp only [ht]
          exact hC b c m (N m) k x)
    rw [h,sub_self,mul_zero] at e
    exact le_antisymm (htop _ _) (sub_nonpos.mp e)
  constructor
  · constructor
    · exact hd
    · intro b c h
      exact le_antisymm (htop _ _) (h.symm.trans_le (hs b c))
    · intro b c e h h'
      have t := htr b c e
      rw [h,h',sub_self,add_zero] at t
      exact le_antisymm (htop _ _) (sub_nonpos.mp t)
  · intro g b c
    exact ⟨fun h => by simpa only [inv_mul_cancel_left] using hleft g⁻¹ _ _ h,
      hleft g b c⟩

/-- All ties on a mark in the support satisfy the equivalence and
left-action laws simultaneously. Countability of G is unnecessary here. -/
theorem tie_laws {d : Shape} {Y : Type} [TopologicalSpace Y] [CompactSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {N : ℕ → ℕ} {R : ℝ} {marks : ℕ → ℕ → E d → Y}
    {μ : Measure Y} [IsFiniteMeasure μ]
    (hw : ∀ W : C(Y,ℝ), Tendsto (fun m => avg fun k : Fin (N m) =>
      ∫ x in closedBall (0 : E d) R, W (marks m k.val x))
      (hyperfilter ℕ).toFilter (𝓝 (∫ y, W y ∂μ)))
    {G : Type} [Group G] (a : G →* Maps d) (ha : ∀ g, uniformD (a g))
    (U : G → G → C(Y,ℝ)) (hb : ∀ g h y, U g h y ≤ 1)
    (he : ∀ g h m k x, U g h (marks m k x) = near (N m) k (a g m x) (a h m x)) :
    ∀ᵐ y ∂μ, Equivalence (fun g h => U g h y = 1) ∧
      ∀ g b c, U (g*b) (g*c) y = 1 ↔ U b c y = 1 := by
  have hsup : ∀ᵐ y ∂μ, y ∈ closure {z | ∃ m k x, marks m k x = z} :=
    of_weak hw isClosed_closure (fun m k x => subset_closure ⟨m,k,x,rfl⟩)
  exact hsup.mono fun y hy => tie_laws_at ha hb he y hy

/-- A binary coordinate records the same answer after changing a tied anchor. -/
theorem tie_tag {G : Type} [Group G] (U : G → G → ℝ)
    (he : Equivalence (fun g h => U g h = 1))
    (hl : ∀ g a b, U (g*a) (g*b) = 1 ↔ U a b = 1)
    (hb : ∀ g h, U g h = 0 ∨ U g h = 1)
    {a b : G} (hab : U a b = 1) (g h : G) : U (g*a) (h*a) = U (g*b) (h*b) := by
  have hg := (hl g a b).mpr hab
  have hh := (hl h a b).mpr hab
  have ht : U (g*a) (h*a) = 1 ↔ U (g*b) (h*b) = 1 :=
    ⟨fun h₁ => he.trans (he.symm hg) (he.trans h₁ hh),
      fun h₁ => he.trans hg (he.trans h₁ (he.symm hh))⟩
  by_cases h₁ : U (g*a) (h*a) = 1
  · exact h₁.trans (ht.mp h₁).symm
  exact ((hb _ _).resolve_right h₁).trans ((hb _ _).resolve_right (mt ht.mpr h₁)).symm

end HTOrbit.Mx


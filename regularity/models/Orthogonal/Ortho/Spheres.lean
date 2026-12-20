import Ortho.Decision

/-! Exact sphere extension and the effect of lowering differentiability. -/
noncomputable section
namespace RegularityProfile.Ortho
open scoped Topology

theorem exact_extensions_at (n r N : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (h : 1 ≤ (r : ℕ∞)) :
    (∀ i : ℕ, i ≤ N →
      ∀ f : C(↥(Metric.sphere (0 : E (i+1)) 1),BOFiber r h n),
        ∃ g : C(↥(Metric.closedBall (0 : E (i+1)) 1),BOFiber r h n),
          ∀ z : ↥(Metric.sphere (0 : E (i+1)) 1),
            g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z) ↔
      N < n + max 2 ((n-1)/(r-1)+1) :=
  (fill_iff (atOrder n r h) N).trans (RegularityProfile.exact_extensions_at n r N hn hr h)

theorem exact_spheres (n r k : ℕ) (hn : 1 ≤ n) (hr : 2 ≤ r)
    (hk : k = n + max 2 ((n-1)/(r-1)+1)) (h : 1 ≤ (r : ℕ∞)) :
    ∃ f : (ℕ → Bool) → C(Sphere k,BOFiber r h n),
      (∀ a b, a ≠ b → ¬(f a).Homotopic (f b)) ∧ ∀ a, ¬Bounds (f a) := by
  let e := atOrder n r h
  obtain ⟨f,ne,big⟩ := RegularityProfile.exact_spheres n r k hn hr hk h
  exact ⟨fun a => e.toFun.comp (f a),
    fun a b hab he => ne a b hab ((free_iff e (f a) (f b)).mp he),
    fun a ha => big a ((bounds_iff e (f a)).mp ha)⟩

theorem change_of_order (n r k : ℕ) (hn : 2 ≤ n) (hr : 2 ≤ r)
    (hk : k = n + max 2 ((n-1)/(r-1)+1)) (h : 1 ≤ (r : ℕ∞)) :
    ∃ f : (ℕ → Bool) → C(Sphere k,BOFiber r h n),
      (∀ a b, a ≠ b → ¬(f a).Homotopic (f b)) ∧
      ∀ a, ¬Bounds (f a) ∧
        (∀ g : C(Sphere k,BOFiber ⊤ le_top n),
          ¬(f a).Homotopic ((lower (hr:=h) (hs:=le_top) le_top n).comp g)) ∧
        Bounds ((lower (hr:=le_rfl) (hs:=h) h n).comp (f a)) ∧
        ∀ s : ℕ, 2 ≤ s → k < n + max 2 ((n-1)/(s-1)+1) →
          ∀ hs : 1 ≤ (s : ℕ∞), ∀ he : (s : ℕ∞) ≤ (r : ℕ∞),
            Bounds ((lower (hr:=hs) (hs:=h) he n).comp (f a)) := by
  obtain ⟨f,distinct,big⟩ := exact_spheres n r k (by omega) hr hk h
  have h₀ : 0 < n := by omega
  refine ⟨f,distinct,fun a => ⟨big a,?_,one_fill n h₀ k k le_rfl _,?_⟩⟩
  · intro g he
    have le : k ≤ 2*n := hk.le.trans (HTPair.firstDegree_le n r hr hn)
    have hg : Bounds g := (sphere_pair n h₀ ⊤ le_top).mpr (.inr (.inr rfl)) k le g
    exact big a ((hg.post _).homotopic he)
  · intro s hs lt q he
    exact (exact_extensions_at n s k (by omega) hs q).mpr lt k le_rfl _

end RegularityProfile.Ortho

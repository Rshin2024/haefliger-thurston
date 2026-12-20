import Range.LMotionSegment
import Range.LCut
import Range.LSmall

/-!
# A compactly supported motion for a chart family with left inverse

Use a single cutoff on the image of the whole parameter-product compactum.
The displacement vanishes globally on the parameter diagonal, although
the prescribed inverse identity is only required on the compactum.
-/
noncomputable section
namespace HTRange.Local

open FiniteTransport Critical.Component Critical.Shift Equiv Set Metric
open FiniteOrderTools.Rapid (Size)
open scoped Topology ContDiff

variable {k n r : ℕ} {U V D : Set (E n)} {F : ChartOn r (Δ k) U}
    {G : Δ k → E n → E n} {χ : E n → ℝ}

/-- Compare nearby parameter values after returning to source coordinates. -/
def displacement (F : ChartOn r (Δ k) U) (G : Δ k → E n → E n) (χ : E n → ℝ)
    (p : Δ k × Δ k) (y : E n) : E n :=
  χ y • (F.f p.2 (G p.1 y) - F.f p.1 (G p.1 y))

theorem displacement_jets (F : ChartOn r (Δ k) U) (hG : Jets r G) (hχ : ContDiff ℝ ∞ χ) :
    Jets r (displacement F G χ) := by
  have ha : Jets r (fun p : Δ k × Δ k => F.f p.1) := F.jets.precomp continuous_fst
  have hb : Jets r (fun p : Δ k × Δ k => F.f p.2) := F.jets.precomp continuous_snd
  have hi : Jets r (fun p : Δ k × Δ k => G p.1) := hG.precomp continuous_fst
  exact mul_jets ((hb.comp hi).sub (ha.comp hi)) hχ

theorem short_moves (hr : 1 ≤ r) (hG : Jets r G)
    (hleft : ∀ t x, x ∈ U → G t (F.f t x) = x)
    (hd : IsCompact D) (hχ : ContDiff ℝ ∞ χ)
    (hon : ∀ t x, x ∈ U → χ (F.f t x) = 1) (hoff : ∀ y ∉ D, χ y = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ShortMoves F D δ := by
  let u := displacement F G χ
  have hj : Jets r u := displacement_jets F hG hχ
  have he (p) (y) (hy : y ∉ D) : u p y = 0 := by
    simp only [u, displacement, hoff y hy, zero_smul]
  have hzero (a : Δ k) (y : E n) : u (a,a) y = 0 := by
    simp only [u, displacement, sub_self, smul_zero]
  obtain ⟨δ,hδ,hs⟩ := uniform_jets hj hd he
  refine ⟨δ,hδ,?_⟩
  intro a b ha hb ho hclose
  let v (t : Δ k) := (a t,b t)
  have hsize (t) : Size ((u ∘ v) t) r (1/2) := by
    apply hs (v t) (a t,a t) _ (hzero _)
    rw [Prod.dist_eq,dist_self]
    exact max_lt hδ (hclose t)
  obtain ⟨p,hp,hpval⟩ := realize_small hr (hj.precomp (ha.prodMk hb)) hd
    (fun t => he (v t)) hsize
  refine ⟨p,hp,?_,?_,?_⟩
  · apply Perm.ext
    intro x
    rw [hpval]
    change x + u (a (origin k),b (origin k)) x = x
    rw [ho,hzero,add_zero]
  · intro t x hx
    rw [hpval]
    exact (congrArg (x + ·) (he (v t) x hx)).trans (add_zero _)
  · intro t x hx
    rw [hpval]
    change F.f (a t) x + χ (F.f (a t) x) •
      (F.f (b t) (G (a t) (F.f (a t) x)) - F.f (a t) (G (a t) (F.f (a t) x))) = _
    rw [hon _ _ hx,hleft _ _ hx,one_smul,add_sub_cancel]

/-- A compact parameter image gives one compact target cutoff for every
short step and every partial product. -/
theorem motion_of_left (F : ChartOn r (Δ k) U) (hr : 1 ≤ r)
    (hU : IsCompact U) (hV : IsOpen V) (into : ∀ t, MapsTo (F.f t) U V)
    (hG : Jets r G) (hleft : ∀ t x, x ∈ U → G t (F.f t x) = x) :
    ∃ A : XObj n r V k, ∀ t x, x ∈ U → A.val.val t (F.f (origin k) x) = F.f t x := by
  let K := Function.uncurry F.f '' ((univ : Set (Δ k)) ×ˢ U)
  have hk : IsCompact K := (isCompact_univ.prod hU).image F.jets.value
  have hv : K ⊆ V := by
    rintro _ ⟨⟨t,x⟩,hx,rfl⟩
    exact into t hx.2
  obtain ⟨D,χ,hd,hdv,hχ,hc,hoff⟩ := cutoff hk hV hv
  have hon (t : Δ k) (x : E n) (hx : x ∈ U) : χ (F.f t x) = 1 :=
    (hc (F.f t x) ⟨(t,x),⟨mem_univ _,hx⟩,rfl⟩).self_of_nhds
  obtain ⟨δ,hδ,hstep⟩ := short_moves hr hG hleft hd hχ hon hoff
  exact hstep.assemble hδ hd hdv

end HTRange.Local


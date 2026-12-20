import Range.GBase
import Mathlib.Analysis.Calculus.MeanValue

/-! # Changes of parameter and spatial chart composition

Along a segment on which the derivative is constant, the mean-value
estimate gives the exact affine formula. This lets a second straight
chart act on the image segment using only its prescribed domain.
-/
noncomputable section
namespace HTRange.Geo
open FiniteTransport Critical.Component Filter
open scoped Topology ContDiff

variable {n r : ℕ} {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
    {K L : Set (E n)}

/-- Agreement on a set whose interior is dense in it also determines
the first derivatives there by continuity. -/
theorem fderiv_eq {f g : E n → E n} (hr : 1 ≤ r) (hd : K ⊆ closure (interior K))
    (hf : ContDiff ℝ r f) (hg : ContDiff ℝ r g) (hfg : Set.EqOn f g K) :
    Set.EqOn (fderiv ℝ f) (fderiv ℝ g) K := by
  have hn : (r : ℕ∞ω) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  have h : Set.EqOn (fderiv ℝ f) (fderiv ℝ g) (interior K) := by
    intro x hx
    have he : f =ᶠ[𝓝 x] g := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hx] with y hy using hfg hy
    exact he.fderiv_eq
  exact (h.closure (hf.continuous_fderiv hn) (hg.continuous_fderiv hn)).mono hd

def identity (r : ℕ) (T : Type) [TopologicalSpace T] (K : Set (E n)) : ChartOn r T K where
  f _ := id
  jets := Jets.const contDiff_id
  inj _ := Set.injOn_id K
  reg _ _ _ := by rw [fderiv_id]; exact isUnit_one

theorem straight_identity (r : ℕ) (T : Type) [TopologicalSpace T] (K : Set (E n)) :
    Straight (identity r T K) := by
  constructor
  · intro t x _
    exact ⟨1,one_pos,by simp [identity,fderiv_id]⟩
  · intro t x y _
    simp [identity,fderiv_id]

def precomp (F : ChartOn r T K) (g : S → T) (hg : Continuous g) : ChartOn r S K where
  f s := F.f (g s)
  jets := F.jets.precomp hg
  inj s := F.inj (g s)
  reg s := F.reg (g s)

theorem straight_precomp {F : ChartOn r T K} (hF : Straight F)
    (g : S → T) (hg : Continuous g) : Straight (precomp F g hg) :=
  ⟨fun s => hF.scalar (g s),fun s => hF.flat (g s)⟩

private lemma diff (hr : 1 ≤ r) (F : ChartOn r T K) (t : T) :
    Differentiable ℝ (F.f t) :=
  (F.jets.regular t).differentiable (by exact_mod_cast (show r ≠ 0 by omega))

def comp (hr : 1 ≤ r) (F : ChartOn r T L) (G : ChartOn r Unit K)
    (h : Set.MapsTo (G.f ()) K L) : ChartOn r T K where
  f t := F.f t ∘ G.f ()
  jets := F.jets.comp (Jets.const (G.jets.regular ()))
  inj t := (F.inj t).comp (G.inj ()) h
  reg t x hx := by
    rw [fderiv_comp x (diff hr F t _) (diff hr G () _)]
    exact (F.reg t _ (h hx)).mul (G.reg () x hx)

theorem comp_fderiv (hr : 1 ≤ r) (F : ChartOn r T L) (G : ChartOn r Unit K)
    (h : Set.MapsTo (G.f ()) K L) (t : T) (x : E n) :
    fderiv ℝ ((comp hr F G h).f t) x =
      (fderiv ℝ (F.f t) (G.f () x)).comp (fderiv ℝ (G.f ()) x) :=
  fderiv_comp x (diff hr F t _) (diff hr G () _)

/-- The image of a straight segment between two points fills the target
segment, so the latter stays in the domain of the next chart. -/
theorem segment_into (hr : 1 ≤ r) {G : ChartOn r T K} (hG : Straight G) (t : T)
    (h : Set.MapsTo (G.f t) K L) {x y : E n} (hxy : segment ℝ x y ⊆ K) :
    segment ℝ (G.f t x) (G.f t y) ⊆ L := by
  have hx := left_mem_segment ℝ x y
  have hy := right_mem_segment ℝ x y
  have hflat (w : E n) (hw : w ∈ segment ℝ x y) :
      ‖fderiv ℝ (G.f t) w - fderiv ℝ (G.f t) x‖ ≤ 0 := by
    have hw' := ((convex_segment x y).segment_subset hx hw).trans hxy
    rw [hG.flat t x w hw',sub_self,norm_zero]
  have he (z : E n) (hz : z ∈ segment ℝ x y) :
      G.f t z - G.f t x = fderiv ℝ (G.f t) x (z-x) := by
    have hb := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
      (fun w _ => diff hr G t w) hflat hx hz
    rw [zero_mul] at hb
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))
  rw [segment_eq_image']
  rintro _ ⟨a,ha,rfl⟩
  have hz : x + a • (y-x) ∈ segment ℝ x y := by
    rw [segment_eq_image']
    exact ⟨a,ha,rfl⟩
  have e := he _ hz
  rw [add_sub_cancel_left,map_smul,← he y hy] at e
  change G.f t x + a • (G.f t y - G.f t x) ∈ L
  rw [← e,add_comm,sub_add_cancel]
  exact h (hxy hz)

theorem straight_comp (hr : 1 ≤ r) {F : ChartOn r T L} {G : ChartOn r Unit K}
    (hF : Straight F) (hG : Straight G) (h : Set.MapsTo (G.f ()) K L) :
    Straight (comp hr F G h) := by
  constructor
  · intro t x hx
    obtain ⟨a,ha,ea⟩ := hF.scalar t _ (h hx)
    obtain ⟨b,hb,eb⟩ := hG.scalar () x hx
    refine ⟨a*b,mul_pos ha hb,?_⟩
    rw [comp_fderiv,ea,eb]
    apply ContinuousLinearMap.ext
    intro v
    simp [mul_smul]
    exact smul_comm b a v
  · intro t x y hxy
    rw [comp_fderiv,comp_fderiv,hG.flat () x y hxy,
      hF.flat t _ _ (segment_into hr hG () h hxy)]

end HTRange.Geo

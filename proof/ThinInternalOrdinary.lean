import ThinInternalPath
import PlaceLists

/-!
# Ordinary homology is unchanged by a smooth path of spatial charts

A common compact representative suffices for every label of a cycle.
The prism uses left multiplication by the compact isotopy, so right
normalizations need not commute with a time-dependent conjugation.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Filter Metric Topology Set AffinePlot Refinement Placement.Linear
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n m : ℕ}

namespace Spatial

variable (F : Spatial E)

lemma admissible {p : Point n → Diff E} (h : Admits p) :
    Admits (fun t => F.action (p t)) := by
  obtain ⟨q,⟨R,U,ho,hs,hk,hq⟩,he⟩ := h
  obtain ⟨r,hr⟩ := ((isCompact_closedBall (0:E) R).image
    F.smooth.continuous).isBounded.subset_closedBall (0:E)
  refine ⟨F.action ∘ q,⟨r,U,ho,hs,?_,?_⟩,fun t => congrArg F.action (he t)⟩
  · intro t ht
    exact (F.fixes (Inside.fixes (u:=q t) (hk t ht)) (mapsTo_iff_image_subset.mpr hr)).inside
  intro z hz
  have hc : ContDiff ℝ ∞ (fun p : Param n × E => (p.1,F.perm.symm p.2)) :=
    contDiff_fst.prodMk (F.inverse.comp contDiff_snd)
  have hf := (hq (z.1,F.perm.symm z.2) hz).comp z hc.contDiffAt
  exact F.smooth.contDiffAt.comp z hf

def plot (x : Plot E n) : Plot E n where
  val t := F.action (x.val t)
  smooth := F.admissible x.smooth
  based := by rw [x.based,map_one]

lemma plot_pull (x : Plot E n) (v : Fin (m+1) → Point n) :
    F.plot (x.pull v) = (F.plot x).pull v := by
  apply Plot.ext
  intro t
  change F.action ((x.pull v).val t) = _
  rw [Plot.pull_apply,Plot.pull_apply,map_mul,map_inv]
  rfl

lemma plot_base : F.plot (Plot.constant (n:=n)) = Plot.constant := by
  apply Plot.ext
  intro t
  change F.action (Plot.constant.val t) = _
  rw [constant_value,map_one]

def ordinaryMap : Model.Map (ordinary E) (ordinary E) where
  f := F.plot
  based _ := F.plot_base
  pull _ _ := F.plot_pull _ _

lemma ordinary_coincide {g : Diff E} {R : ℝ} (e : ∀ z ∈ closedBall (0:E) R, g • z = F.perm z)
    (x : Plot E n) (h : ∀ t, Fixes (closedBall 0 R) (x.val t)) :
    (conjugate g).f x = F.ordinaryMap.f x := by
  apply Plot.ext
  intro t
  change (Stairs.transport g x).val t = F.action (x.val t)
  rw [Stairs.transport_apply]
  apply Subtype.ext
  exact (Region.agree_conj (x:=F.perm) (y:=g.val) (z:=(x.val t).val) e (h t)).symm

end Spatial

omit [FiniteDimensional ℝ E] in
lemma list_ball (s : List (Plot E n)) :
    ∃ R : ℝ, ∀ x ∈ s, ∀ t, Fixes (closedBall 0 R) (x.val t) := by
  choose r hr using fun x : Plot E n => x.support
  obtain ⟨R,hR⟩ := (s.finite_toSet.image r).exists_le
  exact ⟨R,fun x hx t => fixes_le (Inside.fixes (hr x t))
    (closedBall_subset_closedBall (Nat.cast_le.mpr (hR _ ⟨x,hx,rfl⟩)))⟩

theorem Reachable.ordinary {F : Spatial E} (h : Reachable F)
    (z : (ordinary E).complex.H (n+1)) :
    F.ordinaryMap.chain.map (n+1) z = z := by
  obtain ⟨x,rfl⟩ := (Placement.Linear.ordinary E).complex.cls_surj _ z
  obtain ⟨l,hl⟩ := grade_list (M:=Placement.Linear.ordinary E) x.property.1
  obtain ⟨R,hR⟩ := list_ball l
  obtain ⟨g,⟨q,r,hq⟩,e⟩ := h.compact R
  rw [Assembly.ChainMap.map_cls,eq_comm]
  apply ((ordinaryTrack hq).motion n).equal
  apply eq_of_span (f:=(conjugate g).linear) (g:=F.ordinaryMap.linear) _ hl
  rintro _ ⟨y,hy,rfl⟩
  rw [Model.Map.linear_red,Model.Map.linear_red,F.ordinary_coincide e y (hR y hy)]

end HaefligerThurston.ThinArray.Internal

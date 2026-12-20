import FiniteDirect.Order
import FiniteDirect.GermCompose

/-! Inversion of a germ, with continuity for the étale topology. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

lemma inverse_eq {f g : Chart E} {x y : E} (h : x ∈ f.map.source)
    (j : y ∈ g.map.source) (e : x = y) (w : f.map =ᶠ[𝓝 x] g.map) :
    germ f.inverse (f.map x) (f.map.map_source h) =
      germ g.inverse (g.map y) (g.map.map_source j) := by
  subst y
  refine germ_eq.mpr ⟨w.eq_of_nhds,?_⟩
  have ht : Tendsto f.map.symm (𝓝 (f.map x)) (𝓝 x) := by
    have a : ContinuousAt f.map.symm (f.map x) := f.map.symm.continuousAt (f.map.map_source h)
    simpa only [f.map.left_inv h] using a.tendsto
  filter_upwards [f.map.open_target.mem_nhds (f.map.map_source h),
    ht.eventually w,ht.eventually (g.map.open_source.mem_nhds j)] with z hz he hu
  change f.map.symm z = g.map.symm z
  change f.map (f.map.symm z) = g.map (f.map.symm z) at he
  exact (g.map.left_inv hu).symm.trans (congrArg g.map.symm
    (he.symm.trans (f.map.right_inv hz)))

def inverse : Arrow E → Arrow E :=
  Quotient.lift (fun a : Samples E =>
    germ a.1.inverse (a.1.map a.2.val) (a.1.map.map_source a.2.property))
    fun a b p => inverse_eq a.2.property b.2.property p.1 p.2

@[simp] lemma inverse_germ (f : Chart E) (x : E) (h) :
    inverse (germ f x h) = germ f.inverse (f.map x) (f.map.map_source h) := rfl

@[simp] lemma src_inverse (a : Arrow E) : src (inverse a) = tgt a := by
  obtain ⟨f,x,h,rfl⟩ := represent a
  rfl

@[simp] lemma tgt_inverse (a : Arrow E) : tgt (inverse a) = src a := by
  obtain ⟨f,x,h,rfl⟩ := represent a
  exact f.map.left_inv h

@[simp] lemma inverse_inverse (a : Arrow E) : inverse (inverse a) = a := by
  obtain ⟨f,x,h,rfl⟩ := represent a
  refine (inverse_germ f.inverse (f.map x) (f.map.map_source h)).trans ?_
  exact germ_eq.mpr ⟨f.map.left_inv h,EventuallyEq.rfl⟩

@[simp] lemma comp_inverse (a : Arrow E) :
    comp a (inverse a) (src_inverse a).symm = unit (src a) := by
  obtain ⟨f,x,h,rfl⟩ := represent a
  refine (comp_germ f f.inverse x h (f.map.map_source h)).trans ?_
  apply germ_eq.mpr
  refine ⟨rfl,?_⟩
  filter_upwards [f.map.open_source.mem_nhds h] with y hy
  exact f.map.left_inv hy

@[simp] lemma inverse_comp (a : Arrow E) :
    comp (inverse a) a (tgt_inverse a) = unit (tgt a) := by
  have h := comp_inverse (inverse a)
  simpa only [inverse_inverse,src_inverse] using h

@[fun_prop] lemma continuous_inverse : Continuous (inverse (E:=E)) := by
  apply continuous_on_sheets.mpr
  intro f
  have h := continuousOn_iff_continuous_domRestrict.mp f.map.continuousOn
  exact (sheet_continuous f.inverse).comp
    (h.subtype_mk fun t => f.map.map_source t.property)

end FiniteOrderTools.FiniteGerms

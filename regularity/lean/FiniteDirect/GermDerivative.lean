import FiniteDirect.Order
import FiniteDirect.GermInverse

/-! The derivative functor to the one-object topological group of
invertible continuous linear maps, with its usual units topology. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

abbrev GL (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] := (E →L[ℝ] E)ˣ

def linearPart : Arrow E → E →L[ℝ] E :=
  Quotient.lift (fun a : Samples E => fderiv ℝ a.1.map a.2.val)
    fun _ b h => h.2.fderiv_eq.trans (congrArg (fderiv ℝ b.1.map) h.1)

@[simp] lemma linear_germ (f : Chart E) (x : E) (h) :
    linearPart (germ f x h) = fderiv ℝ f.map x := rfl

@[fun_prop] lemma continuous_linearPart : Continuous (linearPart (E:=E)) :=
  continuous_on_sheets.mpr fun f =>
    continuousOn_iff_continuous_domRestrict.mp
      (f.smooth.continuousOn_fderiv_of_isOpen f.map.open_source (by simp))

@[simp] lemma linear_unit (x : E) : linearPart (unit x) = 1 := fderiv_id

lemma product_linear {a b c : Arrow E} (h : RepresentsProduct a b c) :
    linearPart c = linearPart b * linearPart a := by
  obtain ⟨f,g,x,h,j,rfl,rfl,rfl⟩ := h
  have u := (f.smooth.differentiableOn (by simp)).differentiableAt
    (f.map.open_source.mem_nhds h)
  have v := (g.smooth.differentiableOn (by simp)).differentiableAt
    (g.map.open_source.mem_nhds j)
  exact fderiv_comp x v u

lemma linear_comp (a b : Arrow E) (e : tgt a = src b) :
    linearPart (comp a b e) = linearPart b * linearPart a :=
  product_linear (comp_prop a b e)

def derivative (a : Arrow E) : GL E :=
  ⟨linearPart a,linearPart (inverse a),
    by rw [←linear_comp (inverse a) a (tgt_inverse a),inverse_comp,linear_unit],
    by rw [←linear_comp a (inverse a) (src_inverse a).symm,comp_inverse,linear_unit]⟩

@[fun_prop] lemma continuous_derivative : Continuous (derivative (E:=E)) :=
  Units.continuous_iff.mpr ⟨continuous_linearPart,
    continuous_linearPart.comp continuous_inverse⟩

@[simp] lemma derivative_germ (f : Chart E) (x : E) (h) :
    (derivative (germ f x h)).val = fderiv ℝ f.map x := rfl

@[simp] lemma derivative_unit (x : E) : derivative (unit x) = 1 := Units.ext (linear_unit x)

@[simp] lemma derivative_comp (a b : Arrow E) (e : tgt a = src b) :
    derivative (comp a b e) = derivative b * derivative a :=
  Units.ext (linear_comp _ _ _)

@[simp] lemma derivative_inverse (a : Arrow E) :
    derivative (inverse a) = (derivative a)⁻¹ := Units.ext rfl

omit [FiniteDirect.Regularity] in
lemma linear_group : IsTopologicalGroup (GL E) := inferInstance

end FiniteOrderTools.FiniteGerms

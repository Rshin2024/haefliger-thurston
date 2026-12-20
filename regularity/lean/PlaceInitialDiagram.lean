import PlaceInitialLevel

/-!
# Literal expansion and isotropic compression of the diagram input
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear.Initial
open Rapid ThinArray AffinePlot Set Real Filter Metric
open ThinArray.Internal (Spatial)
open ThinArray.Internal.Comparison (Length)

variable {I E F D P : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a b c : Weight I} {n p : ℕ}

def homothety (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (t : ℝ) : E ≃L[ℝ] E :=
  (LinearEquiv.smulOfUnit (Units.mk0 (exp t) (exp_ne_zero t)) : E ≃ₗ[ℝ] E).toContinuousLinearEquiv

lemma homothety_apply (t : ℝ) (x : E) : homothety E t x = exp t • x := rfl

omit [FiniteDimensional ℝ F] in
lemma composed (f g : E ≃L[ℝ] F) (h : Spatial E) (e : ∀ x, f x = g (h.perm x)) (u : Diff E) :
    linearChange f u = linearChange g (h.action u) := by
  apply Subtype.ext
  apply Equiv.ext
  intro y
  have eq : f.symm y = h.perm.symm (g.symm y) := by
    apply f.injective
    rw [f.apply_symm_apply,e,Equiv.apply_symm_apply,g.apply_symm_apply]
  change f (Rapid.act u (f.symm y)) = g (h.perm (Rapid.act u (h.perm.symm (g.symm y))))
  rw [e,eq]

omit [FiniteDimensional ℝ F] in
lemma linear_composed (f g : E ≃L[ℝ] F) (h : Spatial E) (e : ∀ x, f x = g (h.perm x))
    (z : (ordinary E).A) :
    (linearMap f).linear z = (linearMap g).linear (h.ordinaryMap.linear z) := by
  apply Model.on_gen (g:=(linearMap g).linear.comp h.ordinaryMap.linear)
  intro n x
  rw [AddMonoidHom.comp_apply,Model.Map.linear_gen,Model.Map.linear_gen,Model.Map.linear_gen]
  exact congrArg (Model.gen (M:=ordinary F)) (Plot.ext fun _ => composed _ _ h e _)

lemma composition {M N R : Model} (g : Model.Map N R) (f : Model.Map M N)
    (z : M.complex.H p) :
    (g.comp f).chain.map p z = g.chain.map p (f.chain.map p z) := by
  obtain ⟨x,rfl⟩ := M.complex.cls_surj _ z
  simp only [Assembly.ChainMap.map_cls]
  exact congrArg (R.complex.cls p) (Subtype.ext (Model.Map.comp_linear _ _ _))

namespace Stage

variable (t : Stage a b c)

def expansion (_t : Stage a b c) (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (i : I) :
    ((ℝ × D) × P) ≃L[ℝ] Space D P :=
  (stretch (ℝ × D) P (c.val i)).trans (regroup D P).symm

def chart (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (i : I) :
    ((ℝ × D) × P) ≃L[ℝ] Space D P :=
  (t.expansion D P i).trans (homothety (Space D P) (-t.height i))

lemma expansion_at (i : I) (z : (ℝ × D) × P) :
    t.expansion D P i z = (exp (c.val i) * z.1.1,exp (c.val i) • z.1.2,z.2) := rfl

lemma chart_at (i : I) (z : (ℝ × D) × P) :
    t.chart D P i z = exp (-t.height i) • t.expansion D P i z := rfl

theorem coordinate_formula (i : I) (z : (ℝ × D) × P) :
    t.chart D P i z = (shrink D P (t.scales.total i)).symm
      (((t.length.passive P).endpoint (ℝ × D) i).perm z) := by
  rw [chart_at,expansion_at,expand_apply]
  change (exp (-t.height i) * (exp (c.val i)*z.1.1),
    exp (-t.height i) • (exp (c.val i) • z.1.2),exp (-t.height i) • z.2) =
    (exp (t.scales.total i)*z.1.1,exp (t.scales.total i) • z.1.2,
      exp (-t.height i * 1) • z.2)
  rw [← mul_assoc,smul_smul,← exp_add,show -t.height i+c.val i = t.scales.total i by
    rw [t.width,height];ring,mul_one]

def input (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Model.Map (family c (ℝ × D) P) (family a ℝ (D × P)) :=
  (t.scales.release D P).comp ((weightInclusion t.dominates (ℝ × D) P).comp
    ((t.length.passive P).motion (ℝ × D)).simplices)

theorem input_formula (x : (family c (ℝ × D) P).A) (i : I) :
    (slots a ℝ (D × P)).eval ((t.input D P).linear x) i =
      (linearMap (t.chart D P i)).linear ((slots c (ℝ × D) P).eval x i) := by
  rw [input,Model.Map.comp_linear,Model.Map.comp_linear,t.scales.release_at,slot_inclusion,
    linear_composed (t.chart D P i) _ _ (t.coordinate_formula i)]
  apply congrArg (linearMap _).linear
  exact ((t.length.passive P).motion (ℝ × D)).slot_chain i x

end Stage
end HaefligerThurston.Placement.Linear.Initial

import FiniteDirect.Order
import FiniteDirect.Fast
import FiniteDirect.FrameInverse

/-! Contract the global point and its inverse derivative frame together.
The path stays in the plane, where every derivative is a unit. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Fast
open scoped ContDiff unitInterval

variable {X : Type} [TopologicalSpace X] {n i : ℕ}

omit [FiniteDirect.Regularity] in
lemma plane_smul {x : Model n} (hx : x ∈ plane n i) (c : ℝ) : c • x ∈ plane n i := by
  intro j hj
  change c * x j = 0
  rw [hx j hj, mul_zero]

omit [FiniteDirect.Regularity] in
lemma derivative_unit_of_bound {Φ : Model n → Model n} {M : ℝ} (hM : 0 < M)
    {x : Model n} (h : ∀ v, M * ‖v‖ ≤ ‖fderiv ℝ Φ x v‖) : IsUnit (fderiv ℝ Φ x) := by
  apply Front.unit_of_injective
  intro u v huv
  have hi := h (u-v)
  rw [map_sub,huv,sub_self,norm_zero] at hi
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hi hM))

omit [FiniteDirect.Regularity] in
private lemma continuous_units {Z : Type} [TopologicalSpace Z] {F : Z → (Model n →L[ℝ] Model n)}
    (hc : Continuous F) (h : ∀ z, IsUnit (F z)) : Continuous fun z => (h z).unit := by
  apply (Units.isOpenEmbedding_val (R := (Model n →L[ℝ] Model n))).isEmbedding.continuous_iff.mpr
  exact hc.congr fun z => (h z).unit_spec.symm

/-- The pair contracts to the origin with its own frame, with no path
in a prescribed component of the linear group required. -/
theorem contract_pair {r : C(X,Model n)} (hr : ∀ x, r x ∈ plane n i)
    {Φ : Model n → Model n} (hΦ : ContDiff ℝ FiniteDirect.order Φ)
    (hu : ∀ z ∈ plane n i, IsUnit (fderiv ℝ Φ z))
    (M : C(X,FiniteGerms.GL (Model n))) (hm : ∀ x, ((M x)⁻¹).val = fderiv ℝ Φ (r x)) :
    ∃ p, (r.prodMk M).Homotopic (ContinuousMap.const X p) := by
  have hz : (0 : Model n) ∈ plane n i := fun _ _ => rfl
  let z (v : I × X) : Model n := (1-v.1.val) • r v.2
  have cz : Continuous z :=
    (continuous_const.sub continuous_fst.subtype_val).smul (r.continuous.comp continuous_snd)
  have hu' (v : I × X) : IsUnit (fderiv ℝ Φ (z v)) := hu _ (plane_smul (hr v.2) _)
  have cf := continuous_units ((hΦ.continuous_fderiv (by simp)).comp cz) hu'
  refine ⟨(0,(hu 0 hz).unit⁻¹),⟨{
    toFun := fun v => (z v,(hu' v).unit⁻¹)
    continuous_toFun := cz.prodMk cf.inv
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro x
    have e : z (0,x) = r x := by
      change (1-(0:ℝ)) • r x = _
      rw [sub_zero,one_smul]
    refine Prod.ext e ?_
    change (hu' (0,x)).unit⁻¹ = M x
    apply inv_injective
    rw [inv_inv]
    exact Units.ext ((hu' (0,x)).unit_spec.trans ((congrArg (fderiv ℝ Φ) e).trans (hm x).symm))
  intro x
  have e : z (1,x) = 0 := by
    change (1-(1:ℝ)) • r x = 0
    rw [sub_self,zero_smul]
  refine Prod.ext e ?_
  change (hu' (1,x)).unit⁻¹ = (hu 0 hz).unit⁻¹
  apply congrArg Inv.inv
  exact Units.ext ((hu' (1,x)).unit_spec.trans
    ((congrArg (fderiv ℝ Φ) e).trans (hu 0 hz).unit_spec.symm))

theorem inverse_frame {r : C(X,Model n)} (hr : ∀ x, r x ∈ plane n i)
    {Φ : Model n → Model n} (hΦ : ContDiff ℝ FiniteDirect.order Φ)
    (hu : ∀ z ∈ plane n i, IsUnit (fderiv ℝ Φ z)) :
    ∃ M : C(X,FiniteGerms.GL (Model n)), (∀ x, ((M x)⁻¹).val = fderiv ℝ Φ (r x)) ∧
      ∃ p, (r.prodMk M).Homotopic (ContinuousMap.const X p) := by
  have h (x : X) := hu _ (hr x)
  let M : C(X,FiniteGerms.GL (Model n)) := ⟨fun x => (h x).unit⁻¹,
    (continuous_units ((hΦ.continuous_fderiv (by simp)).comp r.continuous) h).inv⟩
  have hm (x : X) : ((M x)⁻¹).val = fderiv ℝ Φ (r x) := by
    change (((h x).unit⁻¹)⁻¹).val = _
    rw [inv_inv,IsUnit.unit_spec]
  exact ⟨M,hm,contract_pair hr hΦ hu M hm⟩

end FiniteOrderTools.FiniteGerms.Fast

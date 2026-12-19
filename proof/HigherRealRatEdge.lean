import HigherRealRatDouble

/-! At horizontal degree zero the group-invariant forms have constant
coefficients. We relate their differential to WeightedCE.d and lift
their pullback using the given CE vanishing on chains. -/

noncomputable section
namespace HaefligerThurston.RationalCE
open WeightedCE ExteriorAlgebra Hopf

lemma factor_on {A B C : Type} [AddCommGroup A] [Module ℚ A]
    [AddCommGroup B] [Module ℚ B] [AddCommGroup C] [Module ℚ C]
    (U : Submodule ℚ A) (d : A →ₗ[ℚ] B) (l : A →ₗ[ℚ] C)
    (h : ∀ z ∈ U, d z = 0 → l z = 0) :
    ∃ m : B →ₗ[ℚ] C, ∀ z ∈ U, m (d z) = l z := by
  let s := d.domRestrict U
  have ho : Function.Surjective s.rangeRestrict := by
    rintro ⟨_,⟨x,rfl⟩⟩
    exact ⟨x,rfl⟩
  obtain ⟨t,ht⟩ := s.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ho)
  obtain ⟨m,hm⟩ := ((l.domRestrict U).comp t).exists_extend
  refine ⟨m,?_⟩
  intro z hz
  let y := s.rangeRestrict ⟨z,hz⟩
  have he : d (t y).val = d z := congrArg Subtype.val (DFunLike.congr_fun ht y)
  have hd := h _ (U.sub_mem (t y).property hz) (by rw [map_sub,he,sub_self])
  rw [map_sub,sub_eq_zero] at hd
  exact (DFunLike.congr_fun hm y).trans hd

namespace Double
variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {ts : Terms} {q : ℕ}

def Const (f : Forms L) := ∀ z x, (f z).val x = (f z).val 0

lemma Const.as_constant {f : Forms L} (h : Const f) (z : E L) :
    f z = constant L ((f z).val 0) := P_ext (h z)

lemma Const.insert {f : Forms L} (h : Const f) (x : L) :
    Const (iop x f) := fun _ => h _

variable [FiniteDimensional ℚ L] [FiniteDimensional ℚ M]
  {ha : AssociativeOn ts L} {hb : AssociativeOn ts M}

lemma Const.invariant {f : Forms L} (h : Const f) (g : GroupOf ha) : (coeffs ha).tr g f = f := by
  apply LinearMap.ext
  intro z;ext x
  exact (h z (law ts g.log x)).trans (h z x).symm

lemma const_of_invariant {f : Forms L} (h : ∀ g, (coeffs ha).tr g f = f) : Const f := by
  intro z x
  have he : (f z).val (law ts x 0) = (f z).val 0 :=
    congrArg (fun b : Forms L => (b z).val 0) (h ⟨x⟩)
  rwa [law_zero] at he

lemma Const.derivative {f : Forms L} (h : Const f) (ts : Terms) (z : E L) :
    D (ρ ts) f z = -f (WeightedCE.d z) := by
  induction z using CliffordAlgebra.left_induction generalizing f with
  | algebraMap c => rw [D_scalar,WeightedCE.d_scalar,map_zero,neg_zero]
  | add a b i j => rw [map_add,i h,j h,map_add,map_add,neg_add]
  | ι_mul z x ih =>
    have hz : ρ ts x (f z) = 0 := by rw [h.as_constant z,ρ_const]
    rw [D_cons,adj_apply,hz,ih (h.insert x),iop_apply,d_cons,map_sub];abel

omit [FiniteDimensional ℚ L] [FiniteDimensional ℚ M] in
lemma Const.pull {f : Forms M} (h : Const f) (u : L →ₗ⁅ℚ⁆ M) :
    Const (liftForm u f) := fun z x =>
  (h (outer u.toLinearMap z) (u x)).trans (h _ (u 0)).symm

theorem ce_edge {u : L →ₗ⁅ℚ⁆ M} (kill : WeightedCE.Kills u (q+1))
    {f : Forms M} (hf : Only (q+1) f) (hc : Const f) (hd : D (ρ ts) f = 0) :
    ∃ b : Forms L, Only q b ∧ Const b ∧ D (ρ ts) b = liftForm u f := by
  let a := liftForm u f
  have h₀ : Const a := hc.pull u
  have h₁ : Only (q+1) a := hf.carry _ _
  let l := (atPoint (0:L)).comp a
  have hz : ∀ z ∈ W ⊤ (q+1), WeightedCE.d z = 0 → l z = 0 := by
    intro z hz e
    obtain ⟨w,_,hw⟩ := kill z hz e
    have ht := hc.derivative ts w
    rw [hd,LinearMap.zero_apply,eq_comm,neg_eq_zero,hw] at ht
    change (f (ExteriorAlgebra.map u.toLinearMap z)).val (u 0) = 0
    rw [ht];rfl
  obtain ⟨m,hm⟩ := factor_on _ _ l hz
  let b := (constant L).comp ((-m).comp (grade q))
  have hb : Const b := fun _ _ => rfl
  have hp : Only q b := (only_grade (-m) q).post _
  refine ⟨b,hp,hb,((hp.differential _).ext h₁ ?_)⟩
  intro z hz
  rw [hb.derivative]
  unfold b
  rw [LinearMap.comp_apply,LinearMap.comp_apply,grade_same (d_mem stable_top hz),
    LinearMap.neg_apply,hm z hz,map_neg,neg_neg]
  exact (h₀.as_constant z).symm

end Double
end HaefligerThurston.RationalCE

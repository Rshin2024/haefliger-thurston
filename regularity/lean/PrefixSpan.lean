import PrefixSpectral
/-!
# Fourier spans and translation invariance

For continuous periodic lifts, containment of the nonzero frequencies
in a real subspace is equivalent to invariance under translation by
its orthogonal complement. This requires no summability of the lift's
coefficients, even before applying the finite multiplier.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase
open MeasureTheory Smooth Evaluation Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {T : ℝ} {f : Space ι → ℂ}
    {S : Submodule ℝ (Space ι)}

def InSpan (S : Submodule ℝ (Space ι)) (f : Space ι → ℂ) : Prop :=
  ∀ m, coeff f m ≠ 0 → freq m ∈ S

omit [DecidableEq ι] in
lemma char_translate (k v x : Space ι) : char k (v+x) = char k v * char k x := by
  rw [char,char,char,inner_add_right,mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

omit [DecidableEq ι] in
lemma char_inverse (k v : Space ι) : char k v * char (-k) v = 1 := by
  rw [←Blend.char_add,add_neg_cancel]
  simp [char]

lemma coeff_translate (hf : Periodic (standard ι) f) (v : Space ι) (m : ι → ℤ) :
    coeff (fun x => f (v+x)) m = char (freq m) v * coeff f m := by
  let F := fun y => char (-freq m) y * f y
  have h : Periodic (standard ι) F := by
    intro u x
    unfold F
    rw [←neg_freq,(freq_dual _).per u,hf u]
  change _ = char (freq m) v * ∫ y in tile (standard ι), F y
  rw [←h.translate volume v,←integral_const_mul]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall;intro x
  dsimp only [F]
  rw [char_translate,←mul_assoc,←mul_assoc,char_inverse,one_mul]

lemma InSpan.invariant (h : InSpan S f) (hc : Continuous f) (hp : Periodic (standard ι) f)
    (v : Space ι) (hv : v ∈ Sᗮ) (x : Space ι) : f (v+x) = f x := by
  have e : Periodic (standard ι) (fun y => f (v+y)) := by
    intro u y;dsimp only;rw [add_left_comm,hp u]
  apply congrFun (coeff_unique (hc.comp (continuous_const.add continuous_id)) hc e hp _) x
  intro m
  change coeff (fun x => f (v+x)) m = _
  rw [coeff_translate hp]
  by_cases hz : coeff f m = 0
  · rw [hz,mul_zero]
  · have he := Submodule.inner_right_of_mem_orthogonal (h m hz) hv
    simp [char,he]

lemma inSpan_of_invariant (hp : Periodic (standard ι) f)
    (h : ∀ v ∈ Sᗮ, ∀ x, f (v+x) = f x) : InSpan S f := by
  intro m hm
  rw [←Submodule.orthogonal_orthogonal S,Submodule.mem_orthogonal']
  intro v hv
  by_contra e
  let y := (2*⟪freq m,v⟫)⁻¹ • v
  have hy : y ∈ Sᗮ := Sᗮ.smul_mem _ hv
  have hw : 2*Real.pi*⟪freq m,y⟫ = Real.pi := by
    rw [show y = _ from (rfl : y = (2*⟪freq m,v⟫)⁻¹ • v),real_inner_smul_right]
    field_simp
  have he := coeff_translate hp y m
  rw [show (fun x => f (y+x)) = f from funext (h y hy),char,hw,Complex.exp_pi_mul_I] at he
  have he' := mul_right_cancel₀ hm ((one_mul (coeff f m)).trans he)
  norm_num at he'

omit [DecidableEq ι] in
lemma InSpan.mono {R : Submodule ℝ (Space ι)} (h : InSpan S f) (hs : S ≤ R) : InSpan R f :=
  fun m hm => hs (h m hm)

lemma InSpan.truncate (h : InSpan S f) (P : Cutoff ι T) : InSpan S (P.truncate f) := by
  intro m hm
  exact h m fun e => hm (by rw [P.symbol,e,mul_zero])

namespace Lift
variable (Y : Lift (standard ι)) {L : ℝ} {v : Spectrum ι} {F E : Submodule ℝ (Space ι)}

def displacement (i : ι) (x : Space ι) : ℂ := (Y.h x - x) i

omit [DecidableEq ι] in
lemma displacement_per (i : ι) : Periodic (standard ι) (Y.displacement i) := by
  intro a x
  rw [displacement,Y.deck,add_sub_add_left_eq_sub,displacement]

omit [DecidableEq ι] in
lemma displacement_cont (i : ι) : Continuous (Y.displacement i) :=
  Complex.continuous_ofReal.comp ((EuclideanSpace.proj (𝕜:=ℝ) i).continuous.comp
    (Y.h.continuous.sub continuous_id))

lemma commutes (h : ∀ i, InSpan F (Y.displacement i)) (w : Space ι) (hw : w ∈ Fᗮ) (x : Space ι) :
    Y.h (w+x) = w+Y.h x := by
  have e : Y.h (w+x) - (w+x) = Y.h x - x := by
    ext i
    exact Complex.ofReal_injective ((h i).invariant (Y.displacement_cont i)
      (Y.displacement_per i) w hw x)
  rw [sub_eq_iff_eq_add] at e
  rw [e];abel

omit [DecidableEq ι] in
lemma derivative_eq {w : Space ι} (h : ∀ x, Y.h (w+x) = w+Y.h x) (x : Space ι) :
    fderiv ℝ Y.h (w+x) = fderiv ℝ Y.h x := by
  have ha : HasFDerivAt (fun y => w+y) (ContinuousLinearMap.id ℝ (Space ι)) x :=
    (hasFDerivAt_id x).const_add _
  have he := (Y.smooth.differentiable (by simp) (w+x)).hasFDerivAt.comp
    (f:=fun y => w+y) x ha
  rw [ContinuousLinearMap.comp_id,show Y.h ∘ (fun y => w+y) = fun y => w + Y.h y
    from funext h] at he
  exact he.unique ((Y.smooth.differentiable (by simp) x).hasFDerivAt.const_add _)

theorem push_span (hv : ∀ i, Trig L (v i))
    (hh : ∀ i, InSpan F (Y.displacement i)) (he : ∀ i, InSpan E (v i)) (i : ι) :
    InSpan (F ⊔ E) (Y.push v i) := by
  apply inSpan_of_invariant (Y.push_per hv i)
  intro w hw x
  have h := Y.commutes hh w (Submodule.orthogonal_le le_sup_left hw)
  have h' : Y.h.symm (w+x) = w+Y.h.symm x := by
    apply Y.h.injective;rw [Homeomorph.apply_symm_apply,h,Homeomorph.apply_symm_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [component,component,h',Y.J_apply,Y.J_apply,Y.derivative_eq h,
    (he j).invariant (hv j).continuous (hv j).periodic w (Submodule.orthogonal_le le_sup_right hw)]

theorem transport_span (hv : ∀ i, Trig L (v i))
    (hh : ∀ i, InSpan F (Y.displacement i)) (he : ∀ i, InSpan E (v i))
    (P : Cutoff ι T) (i : ι) : InSpan (F ⊔ E) (P.truncate (Y.push v i)) :=
  (Y.push_span hv hh he i).truncate P

end Lift
end HaefligerThurston.Prefix.Phase

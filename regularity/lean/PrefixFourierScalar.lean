import PrefixDisplacement
/-!
# Fourier calculus of the real smooth coefficient ring

The spatial differential operators are the same as in the polynomial
BCH calculation. Here the frequencies use the integer cube norm.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded
open MeasureTheory Smooth Phase Torus Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {f g : Fun ι} {L : ℝ}

def lift (f : Fun ι) (x : Space ι) := (value x f:ℂ)
def hat (f : Fun ι) := coeff (lift f)
def Per (f : Fun ι) := Periodic (standard ι) f.val

omit [DecidableEq ι] in
lemma lift_smooth (f : Fun ι) : ContDiff ℝ ∞ (lift f) :=
  Complex.ofRealCLM.contDiff.comp (Smooth.smooth f)

omit [DecidableEq ι] in
lemma lift_per (h : Per f) : Periodic (standard ι) (lift f) :=
  fun a x => congrArg Complex.ofReal (h a x)

omit [DecidableEq ι] in
lemma hat_zero (k : ι → ℤ) : hat 0 k = 0 := by simp [hat,coeff,Lift.coefficient,lift]

omit [DecidableEq ι] in
lemma hat_add (f g : Fun ι) (k : ι → ℤ) : hat (f+g) k = hat f k + hat g k := by
  have a := Blend.integrable ((char_smooth (-freq k)).continuous.mul (lift_smooth f).continuous)
  have b := Blend.integrable ((char_smooth (-freq k)).continuous.mul (lift_smooth g).continuous)
  have e (x : Space ι) : lift (f+g) x = lift f x + lift g x := by simp [lift]
  simp only [hat,coeff,Lift.coefficient,e,mul_add]
  exact integral_add a b

omit [DecidableEq ι] in
lemma hat_sub (f g : Fun ι) (k : ι → ℤ) : hat (f-g) k = hat f k - hat g k := by
  have a := Blend.integrable ((char_smooth (-freq k)).continuous.mul (lift_smooth f).continuous)
  have b := Blend.integrable ((char_smooth (-freq k)).continuous.mul (lift_smooth g).continuous)
  have e (x : Space ι) : lift (f-g) x = lift f x - lift g x := by simp [lift]
  simp only [hat,coeff,Lift.coefficient,e,mul_sub]
  exact integral_sub a b

omit [DecidableEq ι] in
lemma hat_rat (q : ℚ) (f : Fun ι) (k : ι → ℤ) : hat (q • f) k = (q:ℂ)*hat f k := by
  have e : lift (q • f) = fun x => (q:ℂ)*lift f x := by
    funext x;simp [lift,Rat.smul_def]
  rw [hat,hat,e,coeff_mul]

lemma hat_dir (h : Per f) (i : ι) (k : ι → ℤ) :
    hat ((Smooth.chart ι).d i f) k = differential (freq k) (unit i)*hat f k := by
  have e : lift ((Smooth.chart ι).d i f) = dirC (unit i) (lift f) := by
    funext x
    change (↑(fderiv ℝ f.val x (unit i)):ℂ) =
      fderiv ℝ (Complex.ofRealCLM ∘ f.val) x (unit i)
    rw [fderiv_comp _ Complex.ofRealCLM.differentiable.differentiableAt (Smooth.diff f x),
      ContinuousLinearMap.fderiv]
    rfl
  rw [hat,hat,e,coeff_dir (lift_smooth _) (lift_per h)]

lemma expansion (hl : 0 ≤ L) (h : Per f) (hv : ∀ k, L < ‖k‖ → hat f k = 0) :
    lift f = Blend.polyChar (box ι L) (hat f) := by
  have he (k) (hk : k ∉ box ι L) : coeff (lift f) k = 0 := hv k
    (lt_of_not_ge (mt (box_iff hl).mpr hk))
  funext x
  exact (sum_lift (lift_smooth f).continuous (lift_per h)
    (summable_of_ne_finset_zero he) x).unique
    (hasSum_sum_of_ne_finset_zero fun m hm => by
      change coeff (lift f) m * char (freq m) x = _;rw [he m hm,zero_mul])

omit [DecidableEq ι] in
lemma coeff_character (g : Space ι → ℂ) (k m : ι → ℤ) :
    coeff (fun x => char (freq k) x * g x) m = coeff g (m-k) := by
  rw [coeff,coeff,Lift.coefficient,Lift.coefficient]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall;intro x
  dsimp only
  rw [←mul_assoc,←Blend.char_add,Blend.freq_sub]
  exact congrArg (fun a => char a x * g x) (by abel)

lemma convolution (hl : 0 ≤ L) (h : Per f) (hv : ∀ k, L < ‖k‖ → hat f k = 0)
    (g : Fun ι) (m : ι → ℤ) :
    hat (f*g) m = ∑ k ∈ box ι L, hat f k * hat g (m-k) := by
  let W := fun k x => hat f k * (char (freq k) x * lift g x)
  have e : lift (f*g) = fun x => ∑ k ∈ box ι L, W k x := by
    funext x
    have a : lift (f*g) x = lift f x * lift g x := by simp [lift]
    rw [a,expansion hl h hv,Blend.polyChar,Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  have hc (k) : Continuous (W k) :=
    continuous_const.mul ((char_smooth _).continuous.mul (lift_smooth _).continuous)
  rw [hat,e,coeff_sum _ W (fun k _ => hc k)]
  apply Finset.sum_congr rfl;intro k _
  unfold W
  rw [coeff_mul,coeff_character];rfl

end HaefligerThurston.Prefix.Graded

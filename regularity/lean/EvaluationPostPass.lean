import EvaluationPostAverage
/-!
# Smoothing to arbitrary order without solving a moment system

Use S = I − (I − A)^n, with A a compact smooth average. The residual
is an n-fold high pass. Every summand of S has at least one smoothing
factor, so each transfers any desired finite derivative loss.
-/
noncomputable section
namespace HaefligerThurston.Post.Device
open MeasureTheory Factor.Kernel Rapid
open scoped ContDiff
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] (P : Device X)
  {f g : X → X} {R N B : ℝ} {r m : ℕ}

def residual (N : ℝ) : ℕ → (X → X) → X → X
  | 0, f => f
  | n+1, f => residual N n (f-P.avg N f)

def restore (N : ℝ) (n : ℕ) (f : X → X) := f - P.residual N n f

lemma restore_succ (n : ℕ) (f : X → X) :
    P.restore N (n+1) f = P.avg N f + P.restore N n (f-P.avg N f) := by
  rw [restore,residual,restore];abel

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
lemma sub_within (hf : Within f R) (hg : Within g (R+N)) (hn : 0 ≤ N) : Within (f-g) (R+N) := by
  intro x hx
  rw [Pi.sub_apply,hf x (by linarith),hg x hx,sub_zero]

lemma residual_smooth (hf : ContDiff ℝ ∞ f) (hr : Within f R) (hn : 0 < N) (n : ℕ) :
    ContDiff ℝ ∞ (P.residual N n f) ∧ Within (P.residual N n f) (R+n*N⁻¹) := by
  induction n generalizing f R with
  | zero => simpa [residual] using And.intro hf hr
  | succ n ih =>
    rw [residual,Nat.cast_succ,show R+(n+1:ℝ)*N⁻¹ = R+N⁻¹+n*N⁻¹ by ring]
    exact ih (hf.sub (P.avg_smooth hf hr.compact _))
      (sub_within hr (P.avg_inside hr hn) (inv_pos.mpr hn).le)

lemma restore_smooth (hf : ContDiff ℝ ∞ f) (hr : Within f R) (hn : 0 < N) (n : ℕ) :
    ContDiff ℝ ∞ (P.restore N n f) ∧ Within (P.restore N n f) (R+n*N⁻¹) := by
  have h := P.residual_smooth hf hr hn n
  exact ⟨hf.sub h.1,sub_within hr h.2 (by positivity)⟩

lemma residual_est (hf : ContDiff ℝ ∞ f) (hr : Within f R) (hn : 0 < N)
    (h : Size f (r+m) B) : Size (P.residual N m f) r ((N⁻¹)^m*B) := by
  induction m generalizing f R B with
  | zero => simpa only [residual,Nat.add_zero,pow_zero,one_mul] using h
  | succ m ih =>
    rw [residual,pow_succ,mul_assoc]
    exact ih (hf.sub (P.avg_smooth hf hr.compact _))
      (sub_within hr (P.avg_inside hr hn) (inv_pos.mpr hn).le)
      (P.gap hf hr.compact (m:=r+m) (by rwa [Nat.add_assoc]) hn)

lemma restore_bound (hf : ContDiff ℝ ∞ f) (hr : Within f R) (hn : 1 ≤ N)
    (h : Size f r B) (n j : ℕ) :
    Size (P.restore N n f) (r+j) ((2^n-1)*(price Measure.addHaar P.ρ j * N^j)*B) := by
  have hp := zero_lt_one.trans_le hn
  induction n generalizing f B R with
  | zero =>
    rw [restore,residual,sub_self,pow_zero,sub_self,zero_mul,zero_mul]
    intro x i _;simp
  | succ n ih =>
    have a := P.avg_smooth hf hr.compact N
    have e := sub_within hr (P.avg_inside hr hp) (inv_pos.mpr hp).le
    have b := P.restore_smooth (hf.sub a) e hp n
    have u := gain Measure.addHaar P.smooth P.compact hf hr.compact hn h j
    have v := ih (hf.sub a) e (size_sub hf a h (P.avg_contract hf hr.compact h hn))
    rw [restore_succ]
    intro x
    apply (At.add a b.1 (u x) (v x)).mono le_rfl
    rw [pow_succ]; exact le_of_eq (by ring)

open HaefligerThurston.Width

def frequency (n : ℕ) (u : Param) := ((n:ℝ)+1)*u.val⁻¹

lemma freq_lower (n : ℕ) (u : Param) : 1 ≤ frequency n u :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left (Nat.cast_nonneg _))
    ((one_le_inv₀ u.property.1).mpr u.property.2)

lemma freq_pos (n : ℕ) (u : Param) : 0 < frequency n u := zero_lt_one.trans_le (freq_lower _ _)

lemma freq_inv (n : ℕ) (u : Param) : (frequency n u)⁻¹ ≤ u.val := by
  rw [inv_le_iff_one_le_mul₀ (freq_pos _ _),frequency]
  have hu := u.property.1
  field_simp
  linarith

lemma freq_sum (n : ℕ) (u : Param) : n * (frequency n u)⁻¹ ≤ u.val := by
  rw [←div_eq_mul_inv,div_le_iff₀ (freq_pos _ _),frequency]
  have hu := u.property.1
  field_simp
  linarith

def filterMap (n : ℕ) (u : Param) (f : X → X) := P.restore (frequency n u) n f

lemma smooth_reg (hf : ContDiff ℝ ∞ f) (hr : Within f R) (n : ℕ) (u : Param) :
    ContDiff ℝ ∞ (P.filterMap n u f) ∧ Within (P.filterMap n u f) (R+u.val) := by
  have e := P.restore_smooth hf hr (freq_pos n u) n
  exact ⟨e.1,fun x hx => e.2 x ((add_le_add_right (freq_sum n u) R).trans_lt hx)⟩

lemma accuracy (hf : ContDiff ℝ ∞ f) (hr : Within f R) (h : Size f (r+m) B) (u : Param) :
    Size (f-P.filterMap m u f) r (u.val^m*B) := by
  rw [filterMap,restore,sub_sub_cancel]
  exact (P.residual_est hf hr (freq_pos m u) h).mono le_rfl
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (inv_pos.mpr (freq_pos m u)).le
      (freq_inv m u) _) h.nonneg)

def cost (n j : ℕ) := (2^n-1)*price Measure.addHaar P.ρ j * ((n:ℝ)+1)^j

lemma cost_nn (n j : ℕ) : 0 ≤ P.cost n j := by
  have h := price_nn Measure.addHaar P.ρ j
  have e := sub_nonneg.mpr (one_le_pow₀ (n:=n) (by norm_num : (1:ℝ) ≤ 2))
  unfold cost; positivity

theorem gain_bound (hf : ContDiff ℝ ∞ f) (hr : Within f R) (h : Size f r B)
    (m j : ℕ) (u : Param) :
    Size (P.filterMap m u f) (r+j) (P.cost m j * u.val⁻¹^j * B) := by
  apply (P.restore_bound hf hr (freq_lower m u) h m j).mono le_rfl
  unfold cost frequency
  rw [mul_pow]; exact le_of_eq (by ring)

end HaefligerThurston.Post.Device

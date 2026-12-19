import FourierTowerCut
/-!
# One adaptive radius pays for raw tails and every later transport

The transport order is d=r-1 because we work directly with a C^r
displacement gauge. The offset 2·dimension+u+1 pays the two frequency
sums and the requested output order u. The scalar tail factor is
controlled as well as the actual vector field norm.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Cut
open Smooth Prefix Prefix.Phase Prefix.Torus AffinePlot.Sheets Real
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {L E T U B M : ℝ} {r u s d : ℕ} {g : Lifts ι} {F : Torus.Field ι}

def offset (ι : Type) [Fintype ι] (u : ℕ) := 2*Fintype.card ι+u+1

def price (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) :=
  (Lift.price ι (r-1)*2*6^Fintype.card ι) * 2^(7*(r-1)+Fintype.card ι+1)

def tax (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) :=
  Fintype.card ι*(2*6^Fintype.card ι:ℝ) + (1+Fintype.card ι)*price ι r

lemma price_nn (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) : 0 ≤ price ι r := by
  have h := Lift.price_nn ι (r-1)
  unfold price;positivity

lemma tax_nn (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) : 0 ≤ tax ι r := by
  have h := price_nn ι r
  unfold tax;positivity

lemma clearance {n : ℕ} (hL : 1≤L) (he : L≤E) (ht : E≤T) (h : n+(r-s) ≤ d) :
    E^n * (T⁻¹)^d ≤ (L⁻¹)^(r-s) := by
  have h₀ := zero_lt_one.trans_le hL
  have h₁ := h₀.trans_le he
  have h₂ := h₁.trans_le ht
  rw [inv_pow,inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity),inv_mul_eq_div,
    le_div_iff₀ (by positivity)]
  apply le_trans _ (pow_le_pow_right₀ (hL.trans (he.trans ht)) h)
  rw [pow_add]
  exact mul_le_mul (pow_le_pow_left₀ h₁.le ht _)
    (pow_le_pow_left₀ h₀.le (he.trans ht) _) (by positivity) (by positivity)

lemma pay_raw (hL : 1≤L) (hs : offset ι u ≤ s) (hB : 0≤B) :
    Fintype.card ι * (B * (2*6^Fintype.card ι * L⁻¹^(r-u-Fintype.card ι))) ≤
      tax ι r * (1+B) * (L⁻¹)^(r-s) := by
  unfold offset at hs
  have hv : Fintype.card ι * (2*6^Fintype.card ι:ℝ) ≤ tax ι r :=
    le_add_of_nonneg_right (mul_nonneg (by positivity) (price_nn ι r))
  have h : (L⁻¹)^(r-u-Fintype.card ι) ≤ (L⁻¹)^(r-s) :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hL) (by omega)
  apply le_trans _ (mul_le_mul (mul_le_mul hv (le_add_of_nonneg_left zero_le_one) hB (tax_nn _ _))
    h (by positivity) (mul_nonneg (tax_nn _ _) (by positivity)))
  exact le_of_eq (by ring)

lemma pay_factor [Nonempty ι] (hL : 1≤L) (he : L≤U) (ht : 2*2*euclid ι U ≤ T)
    (hr : s≤r) (hs : offset ι u ≤ s) (hB : 0≤B) :
    (1+Fintype.card ι)*factor ι (r-1) u 2 B U T ≤ tax ι r * (1+B) * (L⁻¹)^(r-s) := by
  have hn : (1:ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hE : U≤euclid ι U := le_mul_of_one_le_left (zero_le_one.trans (hL.trans he)) (Real.one_le_sqrt.mpr hn)
  have hT : euclid ι U ≤ T := by linarith
  unfold offset at hs
  have h := clearance (r:=r) (s:=s) (n:=Fintype.card ι) (d:=r-1-u-Fintype.card ι)
    hL (he.trans hE) hT (by omega)
  have hE₀ := (zero_le_one.trans (hL.trans he)).trans hE
  have hT₀ := hE₀.trans hT
  have hp := price_nn ι r
  have hv : (1+Fintype.card ι)*price ι r ≤ tax ι r := le_add_of_nonneg_left (by positivity)
  apply le_trans _ (mul_le_mul (mul_le_mul_of_nonneg_right hv (show 0≤1+B by positivity))
    h (by positivity) (mul_nonneg (tax_nn _ _) (by positivity)))
  unfold factor price
  exact le_of_eq (by ring)

lemma paid {Z : ℝ} (hL : 1≤L) (e : tax ι r*(1+B) ≤ Z * L^(r-s)) :
    tax ι r*(1+B)*(L⁻¹)^(r-s) ≤ Z := by
  rw [inv_pow,←div_eq_mul_inv,div_le_iff₀ (by positivity)]
  exact e

omit [DecidableEq ι] in
lemma first (u : torusGauge g 1 ≤ 1/2) (x : Space ι) : ‖fderiv ℝ (action g) x‖ ≤ 2 := by
  have h := (Tame.size g 1 x 1 le_rfl).trans u
  rw [norm_iteratedFDeriv_one,AffinePlot.Sheets.displacement,
    fderiv_sub ((action_smooth g).differentiable (by simp) x) differentiableAt_id,fderiv_id] at h
  exact (norm_le_norm_sub_add _ _).trans ((add_le_add h ContinuousLinearMap.norm_id_le).trans
    (by norm_num))

omit [DecidableEq ι] in
lemma derivatives (u : torusGauge g 1 ≤ 1/2) (x : Space ι) :
    ‖fderiv ℝ (action g⁻¹) x‖ ≤ 2 := by
  let y := action g⁻¹ x
  let D := fderiv ℝ (action g) y
  let V := fderiv ℝ (action g⁻¹) x
  let I := ContinuousLinearMap.id ℝ (Space ι)
  have e : D.comp V = I := by
    have hu : action g ∘ action g⁻¹ = id := by rw [←action_mul,mul_inv_cancel,action_one]
    have h := fderiv_comp x ((action_smooth g).differentiable (by simp) y)
      ((action_smooth g⁻¹).differentiable (by simp) x)
    change fderiv ℝ (action g ∘ action g⁻¹) x = D.comp V at h
    rw [hu,fderiv_id] at h;exact h.symm
  have h := (Tame.size g 1 y 1 le_rfl).trans u
  rw [norm_iteratedFDeriv_one,AffinePlot.Sheets.displacement,
    fderiv_sub ((action_smooth g).differentiable (by simp) y) differentiableAt_id,fderiv_id] at h
  have hh : ‖(D-I).comp V‖ ≤ (1/2)*‖V‖ :=
    ((D-I).opNorm_comp_le V).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [ContinuousLinearMap.sub_comp,e,show I.comp V = V from rfl,norm_sub_rev] at hh
  change ‖V‖ ≤ _
  have hu : ‖I‖≤1 := ContinuousLinearMap.norm_id_le
  linarith [norm_le_norm_sub_add V I]

end HaefligerThurston.Fourier.Tower.Cut

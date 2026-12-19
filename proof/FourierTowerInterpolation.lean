import FourierTowerWeight
/-!
# Fixed low-order tests on actual periodic lifts

Interpolation is proved using the bounded spatial derivatives of the
lifts. The order and time tests are explicit, including for unchanged
older vertices whose first-order norm is merely bounded by one.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real AffinePlot.Sheets
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] {g : Lifts ι} {T a b d l : ℝ} {n h : ℕ}

def fee (n : ℕ) := HaefligerThurston.Tame.cost n

lemma interpolate (ht : 0≤T) (hd : 0≤d) (eh : h≤n) (e : a+b ≤ d*n)
    (u : torusGauge g 1 ≤ exp (-a*T)) (v : torusGauge g (n+1) ≤ exp (b*T)) :
    torusGauge g (h+1) ≤ fee n * exp ((d*h-a)*T) := by
  let z := exp (-d*T)
  have hz : 0<z := exp_pos _
  have hs : z≤1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd) ht)
  have hk : torusGauge g (n+1)*z^n ≤ exp (-a*T) := by
    apply (mul_le_mul_of_nonneg_right v (pow_nonneg hz.le n)).trans
    unfold z
    rw [←exp_nat_mul,←exp_add,exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right e ht]
  have hm := Tame.bound_at hz u hk
  have hh : Tame.Bound z h g (fee n*exp (-a*T)) :=
    ⟨hm.value,hm.higher.mono eh le_rfl⟩
  apply torusGauge_le
  apply hh.unscale hz hs
  unfold z
  rw [←exp_nat_mul,mul_assoc,←exp_add]
  exact le_of_eq (by ring_nf)

def price (a l : ℝ) (h : ℕ) := (a-l)/(2*((h:ℝ)+1))
def Need (a l b : ℝ) (h n : ℕ) : Prop := h≤n ∧ a+b ≤ price a l h*n
def Paid (a l T : ℝ) (n : ℕ) : Prop := fee n ≤ exp (((a-l)/2)*T)

lemma price_pos (e : l<a) (h : ℕ) : 0 < price a l h :=
  div_pos (sub_pos.mpr e) (by positivity)

lemma enough_order (e : l<a) (b : ℝ) (h : ℕ) :
    ∀ᶠ n : ℕ in atTop, Need a l b h n := by
  have hp := price_pos e h
  have hu : Tendsto (fun n : ℕ => price a l h * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop hp
  filter_upwards [eventually_ge_atTop h,hu.eventually (eventually_ge_atTop (a+b))]
    with n hn he using ⟨hn,he⟩

lemma enough_time (e : l<a) (n : ℕ) : ∀ᶠ T : ℝ in atTop, Paid a l T n := by
  have hu : Tendsto (fun T : ℝ => ((a-l)/2)*T) atTop atTop :=
    tendsto_id.const_mul_atTop (by linarith : 0<(a-l)/2)
  filter_upwards [hu.eventually (eventually_ge_atTop (fee n))] with T h
  unfold Paid
  linarith [Real.add_one_le_exp (((a-l)/2)*T)]

lemma Paid.mono {U : ℝ} (e : l<a) (x : Paid a l T n) (hu : T≤U) : Paid a l U n :=
  x.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu (by linarith)))

theorem low_order (e : l<a) (ht : 0≤T) (hn : Need a l b h n) (hc : Paid a l T n)
    (u : torusGauge g 1 ≤ exp (-a*T)) (v : torusGauge g (n+1) ≤ exp (b*T)) :
    torusGauge g (h+1) ≤ exp (-l*T) := by
  apply (interpolate ht (price_pos e h).le hn.1 hn.2 u v).trans
  apply (mul_le_mul_of_nonneg_right hc (exp_pos _).le).trans
  rw [←exp_add,exp_le_exp]
  have hu : price a l h*((h:ℝ)+1)=(a-l)/2 := by unfold price;field_simp
  have he : (a-l)/2+(price a l h*h-a) ≤ -l := by linarith [price_pos e h]
  linarith [mul_le_mul_of_nonneg_right he ht]

lemma all_lower (e : l<a) (ht : 0≤T) (hn : Need a l b h n) (hc : Paid a l T n)
    (u : torusGauge g 1 ≤ exp (-a*T)) (v : torusGauge g (n+1) ≤ exp (b*T)) :
    ∀ k ≤ h+1, torusGauge g k ≤ exp (-l*T) :=
  fun _ hk => (Tame.gauge_mono g hk).trans (low_order e ht hn hc u v)

end HaefligerThurston.Fourier.Tower

import FourierTowerScheme
/-!
# Subexponential sizes and a single common array witness

The weight covers time addressing, the normalized width envelope and
the growing Fourier radius. Its intermediate witness works for every
fixed spatial order, including simultaneous arrays.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Family
open Filter Real Assembly.Rates
open scoped Topology
variable {J : Type} {p : Bootstrap.Parameters} (f : Family J p)

lemma width_small : Tendsto (fun q => f.width q / f.T q) cofinite (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall fun q => ha.trans_le
      (div_nonneg ((f.X q.1).wnn q.2) (f.pos q).le)
  intro b hb
  apply eventually_pairs
  · exact fun ν => (tendsto_order.mp ((f.X ν).width_small (f.localStep ν))).2 b hb
  let A := p.A/(p.κ-p.d)
  have den : Tendsto (fun r : ℕ => (↑(r-p.s):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat p.s)
  have ht := (den.const_div_atTop p.D).const_mul A
  rw [mul_zero] at ht
  obtain ⟨r,hr,he⟩ := ((eventually_ge_atTop p.r₀).and
    ((tendsto_order.mp ht).2 b hb)).exists
  have lim : Tendsto (fun ν => (f.X ν).wCap r) cofinite
      (𝓝 (A*(p.D/(↑(r-p.s):ℝ)))) := by
    have h := f.size.add (((f.proper.diverge.const_div_atTop 1).add
      ((tendsto_const_nhds (x:=p.D/(↑(r-p.s):ℝ))).add
        (f.proper.diverge.const_div_atTop p.cost))).const_mul A)
    simpa only [Bootstrap.Tower.wCap,Bootstrap.Tower.hCap,A,add_zero,zero_add] using h
  filter_upwards [f.initial r hr,f.proper.diverge.eventually (eventually_ge_atTop ((r:ℝ)*p.cost)),
    (tendsto_order.mp lim).2 b he] with ν hu hc hw
  intro i
  exact ((f.X ν).w_uniform (f.localStep ν) hu hc i).trans_lt hw

def overhead (q : Row J) := 1+log (f.T q)+f.width q+log (f.H q:ℝ)

lemma overhead_one (q : Row J) : 1 ≤ f.overhead q := by
  have h := Real.log_nonneg (show 1 ≤ f.T q by linarith [f.large q])
  exact ((le_add_of_nonneg_right h).trans
    (le_add_of_nonneg_right ((f.X q.1).wnn q.2))).trans
    (le_add_of_nonneg_right ((f.X q.1).h_nn q.2))

lemma overhead_log (q : Row J) : log (f.T q) ≤ f.overhead q :=
  ((le_add_of_nonneg_left zero_le_one).trans
    (le_add_of_nonneg_right ((f.X q.1).wnn q.2))).trans
    (le_add_of_nonneg_right ((f.X q.1).h_nn q.2))

lemma overhead_width (q : Row J) : f.width q ≤ f.overhead q := by
  have a : 0≤1+log (f.T q) :=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith [f.large q]))
  exact (le_add_of_nonneg_left a).trans (le_add_of_nonneg_right ((f.X q.1).h_nn q.2))

lemma overhead_radius (q : Row J) : log (f.H q:ℝ) ≤ f.overhead q :=
  le_add_of_nonneg_left (add_nonneg
    (add_nonneg zero_le_one (Real.log_nonneg (by linarith [f.large q]))) ((f.X q.1).wnn q.2))

lemma overhead_small : Tendsto (fun q => f.overhead q / f.T q) cofinite (𝓝 0) := by
  have log_ratio : Tendsto (fun q => log (f.T q) / f.T q) cofinite (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp f.diverge
  have a := (((f.diverge.const_div_atTop 1).add log_ratio).add f.width_small).add f.radius_small
  simpa only [overhead,add_div,add_zero] using a

lemma overhead_proper : Assembly.Rates.Proper f.overhead := by
  intro b
  apply (f.clock.properT (exp b)).subset
  intro q h
  change f.clock.T q ≤ _
  rw [←f.time]
  exact (log_le_iff_le_exp (f.pos q)).mp ((f.overhead_log q).trans h)

def weight : ThinArray.Weight (Row J) :=
  ⟨f.overhead,fun q => zero_lt_one.trans_le (f.overhead_one q),f.overhead_proper⟩

lemma dominates : Dominates f.T f.overhead := by
  intro M hm
  filter_upwards [f.overhead_small.eventually_le_const (inv_pos.mpr hm)] with q h
  exact (le_inv_mul_iff₀ hm).mp ((div_le_iff₀ (f.pos q)).mp h)

def witness : ThinArray.Witness f.weight where
  val := mid f.overhead f.T
  nonneg q := (zero_le_one.trans (f.overhead_one q)).trans (mid_ge _ _ _)
  faster := (midway f.dominates (fun q => zero_le_one.trans (f.overhead_one q))
    (fun q => (f.pos q).le)).1

lemma witness_gap : Dominates f.T f.witness.val :=
  (midway f.dominates (fun q => zero_le_one.trans (f.overhead_one q))
    (fun q => (f.pos q).le)).2

lemma rapid {a : ℝ} {g : Row J → ℝ} (ha : 0<a)
    (h : ∀ᶠ q in cofinite, g q ≤ exp (-a*f.T q)) :
    Assembly.Rates.Rapid f.witness.val g := by
  rw [f.time_eq] at h
  exact f.clock.rapid ha h (by rw [←f.time_eq];exact f.witness_gap)

end HaefligerThurston.Fourier.Tower.Family

import FourierSigned
import AffinePlotPeriodicSize
import TameCommon
/-!
# Linear high-order estimates on the lift group

The displacement of every smooth periodic lift has bounded derivatives
of all orders. A common spatial scale both handles small high norms and
prevents multiplication of two large high norms.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tame
open Smooth Prefix Prefix.Phase AffinePlot.Sheets Rapid
open HaefligerThurston.Tame
open scoped Topology ContDiff
variable {ι Y : Type} [Fintype ι] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {f : Space ι → Y} {t a b : ℝ} {n : ℕ} {g h : Lifts ι}

lemma bounded_periodic (hf : ContDiff ℝ ∞ f) (hp : Periodic (standard ι) f) :
    BoundedJets f := by
  intro n
  induction n generalizing Y with
  | zero =>
    obtain ⟨B,hB⟩ := hp.bound hf.continuous
    refine ⟨B,fun x i hi => ?_⟩
    rw [show i=0 by omega,norm_iteratedFDeriv_zero];exact hB x
  | succ n ih =>
    obtain ⟨A,hA⟩ := hp.bound hf.continuous
    obtain ⟨B,hB⟩ := ih (hf.fderiv_right (m:=∞) (by simp)) (hp.fd hf)
    refine ⟨max A B,fun x i hi => ?_⟩
    cases i with
    | zero => rw [norm_iteratedFDeriv_zero];exact (hA _).trans (le_max_left _ _)
    | succ i =>
      rw [←norm_iteratedFDeriv_fderiv]
      exact (hB x i (by omega)).trans (le_max_right _ _)

lemma bounded (g : Lifts ι) : BoundedJets (displacement g) :=
  bounded_periodic (regular g).smooth (regular g).per

lemma size (g : Lifts ι) (n : ℕ) : Size (displacement g) n (torusGauge g n) :=
  torusGauge_size (bounded g) n

lemma gauge_nn (g : Lifts ι) (n : ℕ) : 0 ≤ torusGauge g n := (size g n).nonneg

structure Bound (t : ℝ) (n : ℕ) (g : Lifts ι) (a : ℝ) : Prop where
  value : ∀ x, ‖displacement g x‖ ≤ a
  higher : Scaled t (fderiv ℝ (displacement g)) n a

lemma Bound.nn (u : Bound t n g a) : 0 ≤ a := u.higher.nonneg

lemma Bound.unscale (ht : 0<t) (hu : t≤1) (u : Bound t n g a) (e : a ≤ b*t^n) :
    Size (displacement g) (n+1) b := by
  intro x i hi
  cases i with
  | zero =>
    have hb := nonneg_of_mul_nonneg_left (u.nn.trans e) (pow_pos ht n)
    rw [norm_iteratedFDeriv_zero]
    exact (u.value x).trans (e.trans (mul_le_of_le_one_right hb (pow_le_one₀ ht.le hu)))
  | succ i =>
    rw [←norm_iteratedFDeriv_fderiv]
    exact u.higher.unscale ht hu e x _ (Nat.le_of_succ_le_succ hi)

lemma Bound.act (ht : 0≤t) (u : Bound t n g a) :
    Scaled t (fderiv ℝ (action g)) n (a+1) := by
  have e : fderiv ℝ (action g) = fderiv ℝ (displacement g) +
      (fun _ => ContinuousLinearMap.id ℝ (Space ι)) := by
    funext x
    rw [show action g = displacement g + id by rw [displacement,sub_add_cancel],
      fderiv_add ((regular g).smooth.differentiable (by simp) x) differentiableAt_id,fderiv_id]
    rfl
  rw [e]
  apply u.higher.add ht ((regular g).smooth.fderiv_right (by simp)) contDiff_const
  intro i _ x
  by_cases hi : i=0
  · rw [hi,pow_zero,one_mul,norm_iteratedFDeriv_zero]
    exact ContinuousLinearMap.norm_id_le
  · rw [iteratedFDeriv_const_of_ne hi];simp

lemma shift_mul (g h : Lifts ι) :
    displacement (g*h) = displacement g ∘ action h + displacement h := by
  funext x
  simp only [displacement,action_mul,Function.comp_apply,Pi.add_apply,Pi.sub_apply,id_eq]
  abel

lemma Bound.mul (ht : 0<t) (u : Bound t n g a) (v : Bound t n h b) :
    Bound t n (g*h) (chain (n+1)*a*(b+1)^(n+1)+b) := by
  have ha := u.nn
  have hb := v.nn
  constructor
  · intro x
    rw [shift_mul,Pi.add_apply]
    apply (norm_add_le _ _).trans
    apply add_le_add _ (v.value x)
    apply (u.value _).trans
    have c := chain_ge (n+1)
    apply (le_mul_of_one_le_left ha c).trans
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_add_of_nonneg_left hb))
  · have hu := (regular g).smooth.comp (action_smooth h)
    have hv := (regular h).smooth
    have e : fderiv ℝ (displacement (g*h)) =
        fderiv ℝ (displacement g ∘ action h) + fderiv ℝ (displacement h) := by
      funext x
      rw [shift_mul,fderiv_add (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]
      rfl
    rw [e]
    exact (u.higher.compose_d ht (regular g).smooth (action_smooth h)
      (le_add_of_nonneg_left hb) (v.act ht.le)).add ht.le
      (hu.fderiv_right (by simp)) (hv.fderiv_right (by simp)) v.higher

lemma bound_at (ht : 0<t) (lo : torusGauge g 1 ≤ a) (hi : torusGauge g (n+1)*t^n ≤ a) :
    Bound t n g (HaefligerThurston.Tame.cost n*a) := by
  have ha := (gauge_nn g 1).trans lo
  have B := bounded g
  refine ⟨fun x => ((size g 1 x).value.trans lo).trans
    (le_mul_of_one_le_left ha (cost_ge _)),?_⟩
  intro i e x
  rw [norm_iteratedFDeriv_fderiv,mul_comm]
  apply (mul_le_mul_of_nonneg_right (B.le _ x) (pow_nonneg ht.le i)).trans
  have u := Rapid.interpolate B.next ((regular g).smooth.fderiv_right (m:=∞) (by simp)) e ht
  rw [jet_next,jet_next,jet_next] at u
  apply u.trans
  have c : 0 ≤ jet (displacement g) (0+1)+jet (displacement g) (n+1)*t^n :=
    add_nonneg (B.nn _) (mul_nonneg (B.nn _) (by positivity))
  rw [HaefligerThurston.Tame.cost,mul_assoc]
  apply mul_le_mul _ _ c (by positivity)
  · exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le
      (by norm_num) (one_le_pow₀ (by norm_num))) e
  · have h := (size g 1).jet_le.trans lo
    have q := (mul_le_mul_of_nonneg_right (size g (n+1)).jet_le
      (pow_nonneg ht.le n)).trans hi
    change jet (displacement g) 1 + _ ≤ _
    linarith

end HaefligerThurston.Fourier.Tame

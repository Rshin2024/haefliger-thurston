import FourierTowerTail
/-!
# The geometric tail tests for an affordable bootstrap step

The rate at each derivative order is fixed before selection. The step
does not have to supply either of the two desired Fourier inequalities.
They follow from the actual high gauge of the raw lift.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Smooth Prefix Prefix.Phase Prefix.Torus AffinePlot.Sheets Real
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : Bootstrap.Parameters}
  {X : Bootstrap.Tower p} {i u : ℕ} {g : Lifts ι} {F : Torus.Field ι}

def scale (X : Bootstrap.Tower p) (i : ℕ) := exp (-X.T i)
def accuracy (X : Bootstrap.Tower p) (i : ℕ) := exp (-2*p.N*X.T i)
def rawBase (X : Bootstrap.Tower p) (i r : ℕ) := exp (p.C*X.T i)*(1+X.M i r)
def Priced (X : Bootstrap.Tower p) (i : ℕ) (g : Lifts ι) :=
  Cut.tax ι (X.order i) * (1+torusGauge g (X.order i)) ≤
    X.c (X.order i) * rawBase X i (X.order i)

lemma scale_pos (X : Bootstrap.Tower p) (i : ℕ) : 0 < scale X i := exp_pos _
lemma scale_one (X : Bootstrap.Tower p) (i : ℕ) : scale X i ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (X.time_pos i).le)
lemma accuracy_pow {N : ℕ} (hN : p.N = N) :
    accuracy X i = (scale X i)^(N*2) := by
  rw [accuracy,scale,←exp_nat_mul,hN]
  push_cast;ring_nf

lemma base_one (X : Bootstrap.Tower p) (i r : ℕ) : 1 ≤ rawBase X i r :=
  one_le_mul_of_one_le_of_one_le
    (one_le_exp_iff.mpr (mul_nonneg p.Cnn (X.time_pos _).le))
    (le_add_of_nonneg_right (X.Mnn i r))

lemma pricey (ok : X.Ready i) (pay : Priced X i g) :
    Cut.tax ι (X.order i)*(1+torusGauge g (X.order i))*((X.L i:ℝ)⁻¹)^(X.order i-p.s) ≤
      accuracy X i := by
  apply Cut.paid (X.L_ge i)
  apply pay.trans
  unfold rawBase
  rw [←mul_assoc]
  exact ok.tail

omit [DecidableEq ι] in
lemma enough (ok : X.Ready i) (h : Cut.offset ι u ≤ p.s) :
    p.s ≤ X.order i ∧ u+Fintype.card ι < X.order i-1 := by
  have a := p.orderLarge
  have b := ok.selected.2.1
  unfold Cut.offset at h;omega

theorem ordinary (ok : X.Ready i) (h : Cut.offset ι u ≤ p.s) (pay : Priced X i g) :
    Rapid.Size (AffinePlot.Sheets.displacement g -
      select (X.L i:ℝ) (AffinePlot.Sheets.displacement g)) u (accuracy X i) := by
  have a := enough ok h
  have he := Cut.raw (X.L_ge i) (u:=u) (r:=X.order i) (by omega) (regular g)
    (Tame.size g (X.order i))
  exact he.mono le_rfl ((Cut.pay_raw (X.L_ge i) h (Tame.gauge_nn _ _)).trans (pricey ok pay))

theorem scalar_factor [Nonempty ι] (ok : X.Ready i) (h : Cut.offset ι u ≤ p.s)
    (pay : Priced X i g) {L T : ℝ}
    (hl : (X.L i:ℝ) ≤ L) (ht : 2*2*euclid ι L ≤ T) :
    (1+Fintype.card ι)*Cut.factor ι (X.order i-1) u 2 (torusGauge g (X.order i)) L T ≤
      accuracy X i :=
  (Cut.pay_factor (X.L_ge i) hl ht (enough ok h).1 h (Tame.gauge_nn _ _)).trans (pricey ok pay)

theorem nonstationary [Nonempty ι] (ok : X.Ready i) (h : Cut.offset ι u ≤ p.s)
    (pay : Priced X i g) (small : torusGauge g 1 ≤ 1/2)
    {L T M : ℝ} (hl : (X.L i:ℝ) ≤ L) (ht : 2*2*euclid ι L ≤ T)
    (hf : Cube L F) (hm : Small M F) :
    Rapid.Size (Torus.forward (asLift g) F - select (2*T) (Torus.forward (asLift g) F))
      u (accuracy X i*M) := by
  have hd := (enough ok h).2
  have hd' : X.order i-1+1 = X.order i := by omega
  have HH : Evaluation.Frechet (X.order i-1+1) (torusGauge g (X.order i)) (asLift g).moved := by
    rw [hd'];exact Tame.size g _
  have hm' := hm.nn
  have hu := Tame.gauge_nn g (X.order i)
  have h₀ := (X.L_ge i).trans hl
  have hE := euclid_one (ι:=ι) h₀
  have hT : 0 ≤ T := by linarith
  have hP : 0 ≤ Cut.factor ι (X.order i-1) u 2 (torusGauge g (X.order i)) L T := by
    have hp := Lift.price_nn ι (X.order i-1)
    unfold Cut.factor;positivity
  apply (Cut.transport (asLift g) h₀ (by norm_num : (1:ℝ)≤2) hu hm'
    (Cut.first small) (Cut.derivatives small) hd HH hf hm ht).mono le_rfl
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hP).trans
      (scalar_factor ok h pay hl ht)) hm'

end HaefligerThurston.Fourier.Tower

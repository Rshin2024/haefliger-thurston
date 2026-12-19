import FourierTowerVariation
/-!
# Absolute and right-normalized variation of the actual Wall entries

A denominator lift with first-order displacement at most 1/2 has an
inverse derivative bounded by two. Thus a comparison of ordinary
displacements passes directly to the normalized diameter.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Variation
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n k r : ℕ}
  {s : Schedule ι H n} {G : Type} [Monoid G] {π : Projection ι G}
  {g j : G} {A B : ℝ}

omit [DecidableEq ι] in
lemma triangle {u v w : Lifts ι} (a : Rapid.Size (action u-action v) r A)
    (b : Rapid.Size (action v-action w) r B) : Rapid.Size (action u-action w) r (A+B) := by
  rw [←sub_add_sub_cancel (action u) (action v) (action w)]
  exact fun x => Rapid.At.add ((action_smooth u).sub (action_smooth v))
    ((action_smooth v).sub (action_smooth w)) (a x) (b x)

omit [DecidableEq ι] in
lemma reverse {u v : Lifts ι} (a : Rapid.Size (action u-action v) r A) :
    Rapid.Size (action v-action u) r A := by
  rw [←neg_sub]
  intro x i hi
  rw [iteratedFDeriv_neg_apply,norm_neg]
  exact a x i hi

omit [DecidableEq ι] in
lemma ratio {u v : Lifts ι} (a : Rapid.Size (action u-action v) 1 A)
    (b : torusGauge v 1 ≤ 1/2) : torusGauge (u*v⁻¹) 1 ≤ 2*A := by
  have e : AffinePlot.Sheets.displacement (u*v⁻¹) = (action u-action v) ∘ action v⁻¹ := by
    funext x
    have he : action v (action v⁻¹ x) = x := by
      rw [←Function.comp_apply (f:=action v),←action_mul,mul_inv_cancel,action_one,id_eq]
    simp only [AffinePlot.Sheets.displacement,action_mul,Pi.sub_apply,Function.comp_apply,id_eq,he]
  have ha := a.nonneg
  apply torusGauge_le
  rw [e]
  intro x i hi
  interval_cases i
  · rw [norm_iteratedFDeriv_zero,Function.comp_apply]
    exact (a _).value.trans (by linarith)
  · have hs : ContDiff ℝ ∞ (action u-action v) := (action_smooth u).sub (action_smooth v)
    rw [norm_iteratedFDeriv_one,fderiv_comp _
      (hs.differentiable (by simp) _)
      ((action_smooth v⁻¹).differentiable (by simp) _)]
    have hh := a (action v⁻¹ x) 1 le_rfl
    rw [norm_iteratedFDeriv_one] at hh
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hh (Cut.derivatives b x) (norm_nonneg _) ha).trans_eq (mul_comm _ _))

lemma accuracy_lifts (a : s.Accuracy π k 1 g) :
    Rapid.Size (action (π.selected g) - action (flow s.t (π.sectionAt H n s.t g))) 1
      (s.t^(n+2)*s.R^Upgrade.power ι n k 1) := by
  rw [action_flow];exact a

variable [Nonempty ι]

theorem small (h : s.t*s.R^power ι n k ≤ 1)
    (p : s.Principal π (k+1) g) (a : s.Accuracy π k 1 g) :
    torusGauge (π.selected g) 1 ≤ s.t*s.R^power ι n k := by
  let f := flow s.t (π.sectionAt H n s.t g)
  have hm : Stage.Bound (n+2) s.t (s.rad (k+1)) (s.bound (k+1)) (π.sectionAt H n s.t g) :=
    p.linked.fits
  have he : torusGauge f 1 ≤ s.t*firstCost s k := by
    apply (s.generated_high (Upgrade.affordable (pay h)) hm 1).trans
    exact le_of_eq (by unfold Schedule.flowBound firstCost;ring)
  have b : Rapid.Size (action f-action (1:Lifts ι)) 1 (s.t*firstCost s k) :=
    (Tame.size f 1).mono le_rfl he
  have u := triangle (accuracy_lifts a) b
  have ht := pow_le_of_le_one s.pos.le s.unit (by omega : n+2≠0)
  apply (torusGauge_le (g:=π.selected g) u).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (control s k).1 s.pos.le)
  rw [mul_add]
  exact add_le_add_left (mul_le_mul_of_nonneg_right ht
    (pow_nonneg (by linarith [s.limits.large]) _)) _

theorem difference (h : s.t*s.R^power ι n k ≤ 1)
    (p : s.Coherent π (k+1) g j) (a : s.Accuracy π k 1 g) (b : s.Accuracy π k 1 j) :
    Rapid.Size (action (π.selected g)-action (π.selected j)) 1 (s.t^(n+2)*comparison s k) := by
  have e := triangle (triangle (accuracy_lifts a) (flow_close h p.pair)) (reverse (accuracy_lifts b))
  exact e.mono le_rfl (le_of_eq (by unfold comparison;ring))

theorem diameter (h : s.t*s.R^power ι n k ≤ 1/2)
    (p : s.Coherent π (k+1) g j) (a : s.Accuracy π k 1 g) (b : s.Accuracy π k 1 j) :
    torusGauge (π.selected g * (π.selected j)⁻¹) 1 ≤ s.t^(n+2)*s.R^power ι n k := by
  have h₀ := h.trans (show (1:ℝ)/2≤1 by norm_num)
  apply (ratio (difference h₀ p a b) ((small h₀ p.right b).trans h)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (control s k).2 (pow_nonneg s.pos.le _)

end HaefligerThurston.Fourier.Tower.Variation

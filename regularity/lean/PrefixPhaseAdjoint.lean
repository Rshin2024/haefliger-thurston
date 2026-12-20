import PrefixPhaseTorus
/-!
# Periodic adjoint of the gradient vector field
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase
open MeasureTheory Set Metric Filter Smooth Evaluation
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Frame ι}
    {f g : Fun ι} {W : ι → Fun ι} {x : Space ι}
    {H A B C : ℝ} {r m : ℕ}

def Per (b : Frame ι) (f : Fun ι) := Periodic b f.val

omit [DecidableEq ι] in
lemma Per.mul (u : Per b f) (v : Per b g) : Per b (f*g) :=
  fun a x => congrArg₂ (· * ·) (u a x) (v a x)

omit [DecidableEq ι] in
lemma Per.sum {w : ι → Fun ι} (h : ∀ i, Per b (w i)) : Per b (∑ i, w i) := by
  intro a x
  change value (a.val+x) _ = value x _
  rw [map_sum,map_sum]
  exact Finset.sum_congr rfl fun i _ => h i a x

lemma Per.deriv (u : Per b f) (i : ι) : Per b (d i f) :=
  Periodic.dir u (Smooth.smooth f) (unit i)

omit [DecidableEq ι] in
lemma direction_per {p : ι → Fun ι} (h : Nonzero p) (hp : ∀ i, Per b (p i)) (i : ι) :
    Per b (direction p h i) := by
  have e : Per b (square p) := Per.sum (fun i => (hp i).mul (hp i))
  exact (hp i).mul (fun a x => congrArg Inv.inv (e a x))

def adj (W : ι → Fun ι) (f : Fun ι) := ∑ i, d i (W i * f)

lemma adj_per (h : ∀ i, Per b (W i)) (u : Per b f) : Per b (adj W f) :=
  Per.sum fun i => ((h i).mul u).deriv i

def stepPrice (ι : Type) [Fintype ι] (r : ℕ) (H C : ℝ) :=
  Fintype.card ι * 2^r * C * H

omit [DecidableEq ι] in
lemma step_nonneg (ι : Type) [Fintype ι] (r : ℕ) (hH : 1≤H) (hC : 0≤C) :
    0 ≤ stepPrice ι r H C := by unfold stepPrice;positivity

lemma adj_bound (hH : 1≤H) (hC : 0≤C) (hm : m+1 ≤ r)
    (hW : ∀ i, At H r 0 C (W i) x) (hf : At H (m+1) 0 B f x) :
    At H m 0 (stepPrice ι r H C * B) (adj W f) x := by
  have he := At.sum (s:=Finset.univ) (fun i _ =>
    ((((hW i).down hm).mul hf hH).deriv_high i))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at he
  have hB := hf.nn
  apply he.enlarge (by positivity)
  unfold stepPrice
  apply le_trans _ (le_of_eq
    (show Fintype.card ι * (2^r*(C*B)*H) = Fintype.card ι*2^r*C*H*B by ring))
  gcongr
  norm_num

lemma iterated_bound (hH : 1≤H) (hC : 0≤C) (hm : m ≤ r)
    (hW : ∀ i, At H r 0 C (W i) x) (hf : At H m 0 B f x) :
    |value x ((adj W)^[m] f)| ≤ stepPrice ι r H C ^ m * B := by
  induction m generalizing B f with
  | zero => simpa using hf.base
  | succ m ih =>
    rw [Function.iterate_succ_apply,pow_succ,mul_assoc]
    exact ih (by omega) (adj_bound hH hC hm hW hf)

def wave (b : Frame ι) (p : ι → Fun ι) (ψ : Space ι → ℂ) (R : ℝ) :=
  ContDiff ℝ ∞ ψ ∧ Periodic b ψ ∧ (∀ x, ‖ψ x‖ = 1) ∧
  ∀ x i, fderiv ℝ ψ x (unit i) = value x (p i) • (Complex.I * R * ψ x)

variable (μ : Measure (Space ι)) [μ.IsAddHaarMeasure] {ψ : Space ι → ℂ} {R : ℝ}

def pair (μ : Measure (Space ι)) (b : Frame ι) (ψ : Space ι → ℂ) (f : Fun ι) :=
  ∫ x in tile b, value x f • ψ x ∂μ

lemma by_parts (u : Per b f) (hψ : ContDiff ℝ ∞ ψ) (hw : Periodic b ψ) (i : ι) :
    (∫ x in tile b, value x f • fderiv ℝ ψ x (unit i) ∂μ) = -pair μ b ψ (d i f) := by
  have hs : ContDiff ℝ ∞ (f.val • ψ) := (Smooth.smooth f).smul hψ
  have hp : Periodic b (f.val • ψ) :=
    fun a x => congrArg₂ (· • ·) (u a x) (hw a x)
  have e := derivative_zero μ hs hp (unit i)
  let U := fun x => value x f • fderiv ℝ ψ x (unit i)
  let V := fun x => value x (d i f) • ψ x
  have hU : Continuous U := (Smooth.smooth f).continuous.smul
    ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hV : Continuous V := (Smooth.smooth (d i f)).continuous.smul hψ.continuous
  have hd : (fun x => fderiv ℝ (f.val • ψ) x (unit i)) = fun x => U x + V x := by
    funext x
    rw [fderiv_smul (Smooth.diff f x) (hψ.differentiable (by simp) x)]
    rfl
  rw [hd,integral_add (on_tile μ b hU) (on_tile μ b hV)] at e
  exact eq_neg_of_add_eq_zero_left e

end HaefligerThurston.Prefix.Phase

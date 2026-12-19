import FourierGaugeLifts
/-!
# Convex combinations of close periodic lifts at all spatial orders
-/
noncomputable section
namespace HaefligerThurston.Fourier.Gauge
open Rapid
open scoped Topology ContDiff NNReal

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n m k r j : ℕ} {a b c d C : ℝ} {f : E → F} {x y : E → E}

open AffinePlot AffinePlot.Sheets Smooth Prefix Prefix.Torus

lemma sum_size {ι : Type} (s : Finset ι) (v : ι→E→F) (c : ι→ℝ)
    (h : ∀ i, ContDiff ℝ ∞ (v i)) (w : ∀ i, Size (v i) n (c i)) :
    Size (∑ i∈s, v i) n (∑ i∈s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    intro x i _
    rw [show (0 : E→F) = (fun _ => 0) from rfl,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
  | @insert i s he ih =>
    rw [Finset.sum_insert he,Finset.sum_insert he]
    have hs : ContDiff ℝ ∞ (∑j∈s, v j) := by
      rw [show (∑j∈s, v j) = fun x => ∑j∈s, v j x from funext fun _ => Finset.sum_apply ..]
      exact ContDiff.sum (fun j _ => h j)
    exact add (h i) hs (w i) ih

lemma mix_smooth {v : Fin (m+1)→E→F} (h : ∀ i, ContDiff ℝ ∞ (v i)) (t : Point m) :
    ContDiff ℝ ∞ (fun x => mix (fun i => v i x) t.val) := by
  simp only [mix_apply]
  exact ContDiff.sum (fun i _ => contDiff_const.smul (h i))

lemma mix_size {v : Fin (m+1)→E→F} (h : ∀ i, ContDiff ℝ ∞ (v i)) (t : Point m)
    (hv : ∀ i, Size (v i) n a) :
    Size (fun x => mix (fun i => v i x) t.val) n a := by
  have e := sum_size (n:=n) Finset.univ (fun i => t.val i • v i) (fun i => t.val i * a)
    (fun i => contDiff_const.smul (h i)) (fun i => by
      intro x j hj
      rw [iteratedFDeriv_const_smul_apply ((h i).of_le (by simp)).contDiffAt,norm_smul,
        Real.norm_of_nonneg (positive t i)]
      exact mul_le_mul_of_nonneg_left (hv i _ j hj) (positive t i))
  rw [←Finset.sum_mul,weights,one_mul] at e
  have q : (fun x => mix (fun i => v i x) t.val) = ∑ i, t.val i • v i := by
    funext x;rw [mix_apply,Finset.sum_apply];rfl
  rwa [q]

variable {ι : Type} [Fintype ι] {v : Fin (m+1)→Lifts ι} {t : Point m}
  {g : Lifts ι} {y : Space ι}

def linear (v : Fin (m+1)→Lifts ι) (t : Point m) :=
  fun x => mix (fun i => action (v i) x) t.val

lemma linear_formula (v : Fin (m+1)→Lifts ι) (t : Point m) :
    linear v t - id = fun x => mix (fun i => AffinePlot.Sheets.displacement (v i) x) t.val := by
  funext x
  simp only [linear,AffinePlot.Sheets.displacement,Pi.sub_apply,mix_sub,mix_const]

lemma linear_size (t : Point m) (h : ∀ i, torusGauge (v i) n≤a) :
    Size (linear v t-id) n a := by
  rw [linear_formula]
  exact mix_size (fun i => (regular (v i)).smooth) t
    (fun i => (Tame.size _ _).mono le_rfl (h i))

lemma linear_shift (t : Point m) (h : ∀ i, Commutes y (action (v i))) :
    Commutes y (linear v t) := by
  intro x
  unfold linear
  unfold Commutes at h
  simp only [mix_apply,h,smul_add,Finset.sum_add_distrib,←Finset.sum_smul,weights,one_smul]

lemma blend [Nonempty ι] (t : Point m) (h : ∀ i, torusGauge (v i) 1≤1/2) :
    ∃ g : Lifts ι, action g=linear v t :=
  lift (mix_smooth (fun i => action_smooth (v i)) t) (linear_size t h)
    (fun _ => linear_shift t (fun i => action_deck (v i) _))

end HaefligerThurston.Fourier.Gauge

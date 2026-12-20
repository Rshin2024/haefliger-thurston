import FourierGraphLocal
/-!
# A common cutoff glues ambient extensions even away from the simplex
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

namespace Sheet
open Filter
variable {X : Type} {c d b : ι→ℝ} {x y : Space ι} {r : ℝ}

open Rapid

def mask (c : ι→ℝ) (r : ℝ) (x : Space ι) :=
  ∏ i, (1-(button (c i) (r/2) (project x i)).val)

lemma mask_smooth (c : ι→ℝ) (h : 0<r) (e : r≤1/4) :
    ContDiff ℝ ∞ (mask c r) := by
  unfold mask
  apply contDiff_prod
  intro i _
  exact contDiff_const.sub (smooth_weight i (c i) (half_pos h) (by linarith))

lemma mask_one (e : project x∉seam c r) : mask c r x=1 := by
  unfold mask
  apply Finset.prod_eq_one
  intro i _
  have a : ¬collar (c i) (2*(r/2)) (project x i) := by
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
    exact fun h => e (Set.mem_iUnion.mpr ⟨i,h⟩)
  rw [button,dite_eq_right a]
  exact sub_zero _

lemma mask_zero (h : 0<r) (e : r≤1/4) (a : project x ∈ seam c (r/2)) :
    mask c r x=0 := by
  obtain ⟨i,y,f,g⟩ := Set.mem_iUnion.mp a
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  rw [←f,formula (half_pos h) (by linarith) (g.trans_lt (by linarith)),cut_one (half_pos h) g,
    sub_self]

lemma mask_bound (c : ι→ℝ) (h : 0<r) (e : r≤1/4) :
    BoundedJets (mask c r) := by
  apply Tame.bounded_periodic (mask_smooth _ h e)
  intro v x
  rw [mask,mask,project_deck]

def price (c : ι→ℝ) (h : 0<r) (e : r≤1/4) (n : ℕ) :=
  (mask_bound c h e n).choose

lemma price_nn (c : ι→ℝ) (h : 0<r) (e : r≤1/4) (n : ℕ) : 0 ≤ price c h e n :=
  ((mask_bound c h e n).choose_spec 0).nonneg

end Sheet

end HaefligerThurston.Fourier.Graph

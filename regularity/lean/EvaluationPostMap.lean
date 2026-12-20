import EvaluationPostPass
/-!
# Letterwise smoothing as an actual compactly supported diffeomorphism

The total operation has a fallback away from the small-input domain.
The low estimate verifies the derivative test on every admissible sample.
-/
noncomputable section
namespace HaefligerThurston.Post
open Rapid Width
open scoped ContDiff NNReal
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {g : Diff X} {R : ℝ}

lemma within_move (h : Inside g.val R) : Within (move g) R := by
  intro x hx
  exact sub_eq_zero.mpr (h x hx)

lemma inside_move (h : Within (move g) R) : Inside g.val R :=
  fun x hx => sub_eq_zero.mp (h x hx)

lemma move_within (g : Diff X) : ∃ r, Within (move g) r := by
  obtain ⟨r,h⟩ := support g
  exact ⟨r,within_move h⟩

variable [FiniteDimensional ℝ X] [Nontrivial X]

lemma perturb {f : X → X} (hf : ContDiff ℝ ∞ f) (hr : Within f R)
    (hd : Size f 1 (1/2)) : ∃ g : Diff X, move g = f := by
  let k : ℝ≥0 := ⟨1/2,by norm_num⟩
  have hk : k < 1 := by exact (show (1:ℝ)/2 < 1 by norm_num)
  have he (x : X) : ‖fderiv ℝ f x‖₊ ≤ k :=
    show ‖fderiv ℝ f x‖ ≤ (1:ℝ)/2 from ((hd x).next).value
  obtain ⟨u,hu,h₁,h₂⟩ := Factor.perturbation hf hk he
  have g : u.toEquiv ∈ Rapid.group X := by
    refine ⟨h₁,h₂,R,fun x hx => ?_⟩
    change u x = x
    rw [hu,hr x hx,add_zero]
  refine ⟨⟨_,g⟩,?_⟩
  funext x
  change u x - x = f x
  rw [hu,add_sub_cancel_left]

namespace Device
variable [MeasurableSpace X] [BorelSpace X] (P : Device X) {n r j : ℕ} {u : Param}

def Ready (n : ℕ) (g : Diff X) := P.cost n 0 * gauge g 1 ≤ 1/2

omit [Nontrivial X] in
lemma bound (n j : ℕ) (u : Param) (g : Diff X) (r : ℕ) :
    Size (P.filterMap n u (move g)) (r+j) (P.cost n j * u.val⁻¹^j * gauge g r) := by
  obtain ⟨_,h⟩ := move_within g
  exact P.gain_bound (smooth_move g) h (gauge_size g r) n j u

lemma exists_result (u : Param) (h : P.Ready n g) :
    ∃ a : Diff X, move a = P.filterMap n u (move g) := by
  obtain ⟨_,hr⟩ := move_within g
  have e := P.smooth_reg (smooth_move g) hr n u
  refine perturb e.1 e.2 ((P.bound n 0 u g 1).mono le_rfl ?_)
  rw [pow_zero,mul_one]
  exact h

def smoothDiff (n : ℕ) (u : Param) (g : Diff X) : Diff X := by
  classical
  exact if h : P.Ready n g then (P.exists_result u h).choose else 1

lemma formula (h : P.Ready n g) (u : Param) :
    move (P.smoothDiff n u g) = P.filterMap n u (move g) := by
  rw [smoothDiff,dite_eq_left h]
  exact (P.exists_result u h).choose_spec

lemma inside (h : Inside g.val R) (n : ℕ) (u : Param) :
    Inside (P.smoothDiff n u g).val (R+u.val) := by
  by_cases he : P.Ready n g
  · apply inside_move
    rw [P.formula he]
    exact (P.smooth_reg (smooth_move g) (within_move h) _ _).2
  · rw [smoothDiff,dite_eq_right he]
    exact fun _ _ => rfl

lemma high (g : Diff X) (n r j : ℕ) (u : Param) :
    gauge (P.smoothDiff n u g) (r+j) ≤ P.cost n j * u.val⁻¹^j * gauge g r := by
  by_cases he : P.Ready n g
  · apply gauge_le
    rw [P.formula he]
    exact P.bound n j u g r
  · rw [smoothDiff,dite_eq_right he,gauge_one]
    exact mul_nonneg (mul_nonneg (P.cost_nn ..) (pow_nonneg (inv_pos.mpr u.property.1).le _))
      (gauge_nn ..)

lemma change (h : P.Ready n g) (u : Param) (r : ℕ) :
    Size (move g - move (P.smoothDiff n u g)) r (u.val^n * gauge g (r+n)) := by
  obtain ⟨_,hr⟩ := move_within g
  rw [P.formula h]
  exact P.accuracy (smooth_move g) hr (gauge_size g _) _

end Device
end HaefligerThurston.Post

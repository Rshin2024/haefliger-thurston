import FiniteCritical.RapidNorm
import Mathlib.Tactic.Ring

/-!
# Displacements of finite differentiability

Pointwise chain rule estimates separate the term where the inner map is
differentiated as the identity. Only lower derivatives of its displacement
need to be small. This is useful for recovering the missing inverse order.
-/

noncomputable section

namespace Critical.Calculus

open FiniteOrderTools.Rapid
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r n : ℕ} {a b : ℝ} {x : E} {f : E → F} {g : E → E}

/-- A single nondecreasing sequence of constants for the top-order error. -/
def cost : ℕ → ℝ
  | 0 => 1
  | n+1 => cost n + (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)) * n.factorial * 2^n

theorem cost_mono : Monotone cost := by
  apply monotone_nat_of_le_succ
  intro n
  rw [cost]
  exact le_add_of_nonneg_right (by positivity)

theorem cost_ge (n : ℕ) : 1 ≤ cost n := cost_mono (Nat.zero_le n)

theorem cost_nonneg (n : ℕ) : 0 ≤ cost n := zero_le_one.trans (cost_ge n)

theorem lower (hf : ContDiff ℝ r f) (hn : n ≤ r) : ContDiff ℝ n f :=
  hf.of_le (by exact_mod_cast hn)

theorem size_mono (h : Size f r a) (hn : n ≤ r) (he : a ≤ b) : Size f n b :=
  fun y => (h y).mono hn he

theorem size_nonneg (h : Size f r a) : 0 ≤ a := (h 0).nonneg

/-- A displacement estimate suffices to control the positive derivatives of a map. -/
theorem positive_jet (hg : ContDiff ℝ n g) (h : At (g - id) n x b)
    (j : ℕ) (hj : 1 ≤ j) (hn : j ≤ n) :
    ‖iteratedFDeriv ℝ j g x‖ ≤ (b+1)^j := by
  have H : ContDiff ℝ j (g - id) := (lower hg hn).sub contDiff_id
  have he : iteratedFDeriv ℝ j g x =
      iteratedFDeriv ℝ j (g - id) x + iteratedFDeriv ℝ j (id : E → E) x := by
    rw [← Pi.add_apply, ← iteratedFDeriv_add H contDiff_id, sub_add_cancel]
  rw [he]
  exact (norm_add_le _ _).trans <| (add_le_add (h _ hn) (id_bound _ hj _)).trans <|
    le_self_pow₀ (le_add_of_nonneg_left h.nonneg) (by omega : j ≠ 0)

/-- A rougher estimate valid for large inner displacements as well. -/
theorem at_comp (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (h : At f n (g x) a) (k : At (g - id) n x b) :
    At (f ∘ g) n x (n.factorial * a * (b+1)^n) := by
  intro i hi
  have hh : (i.factorial : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hi
  have ha := h.nonneg
  have hb := k.nonneg
  apply (norm_iteratedFDeriv_comp_le (n := i) hf hg (by exact_mod_cast hi) x
    (h.mono hi le_rfl) (fun j hj e => positive_jet hg k j hj (e.trans hi))).trans
  exact mul_le_mul (mul_le_mul_of_nonneg_right hh ha)
    (pow_le_pow_right₀ (le_add_of_nonneg_left hb) hi) (by positivity) (by positivity)

theorem size_comp (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (h : Size f n a) (k : Size (g - id) n b) :
    Size (f ∘ g) n (n.factorial * a * (b+1)^n) :=
  fun y => at_comp hf hg (h _) (k y)


private theorem paired {p : E → E →L[ℝ] F} {q : E → E →L[ℝ] E}
    (hp : ContDiff ℝ n p) (hq : ContDiff ℝ n q) (h : At p n x a) (k : At q n x b) :
    ‖iteratedFDeriv ℝ n (fun y => ContinuousLinearMap.compL ℝ E E F (p y) (q y)) x‖ ≤
      (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ)) * a * b := by
  have u := (ContinuousLinearMap.compL ℝ E E F).norm_iteratedFDeriv_le_of_bilinear
    (n := n) hp hq x le_rfl
  refine u.trans ?_
  refine (mul_le_of_le_one_left (by positivity) (ContinuousLinearMap.norm_compL_le ..)).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hx := Finset.mem_range.mp hi
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h _ (by omega)) (by positivity))
    (k _ (Nat.sub_le _ _)) (norm_nonneg _) (mul_nonneg (by positivity) h.nonneg)

private theorem split_first (hf : ContDiff ℝ (n+1 : ℕ) f) (hg : ContDiff ℝ (n+1 : ℕ) g) :
    fderiv ℝ (f ∘ g) = (fderiv ℝ f ∘ g) +
      (fun y => ContinuousLinearMap.compL ℝ E E F ((fderiv ℝ f ∘ g) y)
        (fderiv ℝ (g - id) y)) := by
  have hd := hg.differentiable (by simp)
  funext y
  rw [fderiv_comp _ (hf.differentiable (by simp) _) (hd y),
    Pi.add_apply, fderiv_sub (hd y) differentiableAt_id, fderiv_id]
  ext v
  simp [ContinuousLinearMap.compL_apply]

/-- Removing the leading term costs one factor of the inner displacement.
The outer function is evaluated at the new point, without any extra derivative.
The highest inner derivative is allowed to be large. -/
theorem composition_error (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (ha : 0 ≤ a) (h : ∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j f (g x)‖ ≤ a)
    (k : At (g - id) n x b) (k' : At (g - id) (n-1) x 1) :
    ‖iteratedFDeriv ℝ n (f ∘ g) x - iteratedFDeriv ℝ n f (g x)‖ ≤ cost n * a * b := by
  have hb := k.nonneg
  induction n generalizing F with
  | zero =>
    have eq : iteratedFDeriv ℝ 0 (f ∘ g) x = iteratedFDeriv ℝ 0 f (g x) := by
      ext
      simp
    rw [eq, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (cost_nonneg _) ha) hb
  | succ n ih =>
    have hfx : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by simp)
    have hgd : ContDiff ℝ n (fderiv ℝ (g - id)) :=
      (show ContDiff ℝ (n+1 : ℕ) (g - id) from hg.sub contDiff_id).fderiv_right (by simp)
    have hg' := lower hg (Nat.le_succ n)
    have hp : At (fderiv ℝ f) n (g x) a := by
      intro i hi
      rw [norm_iteratedFDeriv_fderiv]
      exact h _ (Nat.succ_pos _) (Nat.succ_le_succ hi)
    have hh := ih hfx hg' (fun j _ hj => hp j hj) (k.mono (Nat.le_succ _) le_rfl)
      (k'.mono (by omega) le_rfl)
    have hc := at_comp hfx hg' hp k'
    have hv := paired (hfx.comp hg') hgd hc k.next
    have he := ((ContinuousLinearMap.compL ℝ E E F).contDiff.comp (hfx.comp hg')).clm_apply hgd
    rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right,
      Function.comp_apply, Function.comp_apply, ← dist_eq_norm_sub,
      (continuousMultilinearCurryRightEquiv' ℝ n E F).symm.isometry.dist_eq,
      dist_eq_norm_sub]
    change ‖iteratedFDeriv ℝ n (fderiv ℝ (f ∘ g)) x -
        iteratedFDeriv ℝ n (fderiv ℝ f) (g x)‖ ≤ _
    erw [split_first hf hg, iteratedFDeriv_add (hfx.comp hg') he, Pi.add_apply,
      add_sub_right_comm]
    refine (norm_add_le _ _).trans ((add_le_add hh hv).trans ?_)
    rw [cost, show (1 : ℝ) + 1 = 2 by norm_num]
    exact le_of_eq (by ring)

theorem norm_jet_comp (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (h : At f n (g x) a) (k : At (g - id) n x b) (k' : At (g - id) (n-1) x 1) :
    ‖iteratedFDeriv ℝ n (f ∘ g) x‖ ≤ a + cost n * a * b := by
  have he := composition_error hf hg h.nonneg (fun i _ e => h i e) k k'
  have ht := norm_add_le (iteratedFDeriv ℝ n (f ∘ g) x - iteratedFDeriv ℝ n f (g x))
    (iteratedFDeriv ℝ n f (g x))
  rw [sub_add_cancel] at ht
  exact ht.trans ((add_le_add he (h n le_rfl)).trans_eq (add_comm _ _))

/-- Norm of a composite with an almost identity inner map. -/
theorem comp (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g)
    (h : At f n (g x) a) (k : At (g - id) n x b) (hb : b ≤ 1) :
    At (f ∘ g) n x (a * (1 + cost n * b)) := by
  intro i hi
  have hh := norm_jet_comp (lower hf hi) (lower hg hi) (h.mono hi le_rfl)
    (k.mono hi le_rfl) (k.mono (by omega) hb)
  refine hh.trans ?_
  calc
    _ ≤ a + cost n * a * b := add_le_add_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (cost_mono hi) h.nonneg) k.nonneg) _
    _ = _ := by ring

variable {u v : E → E}

theorem product_at (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v)
    (h : At (u - id) n (v x) a) (k : At (v - id) n x b) (hb : b ≤ 1) :
    At (u ∘ v - id) n x (b + a * (1 + cost n * b)) := by
  have he : u ∘ v - id = (v - id) + (u - id) ∘ v := by
    funext y
    simp only [Pi.sub_apply, Pi.add_apply, Function.comp_apply, id_eq]
    abel
  have hm : ContDiff ℝ n (u - id) := hu.sub contDiff_id
  have hg : ContDiff ℝ n (v - id) := hv.sub contDiff_id
  have hw := comp hm hv h k hb
  rw [he]
  intro j hj
  rw [iteratedFDeriv_add (lower hg hj) (lower (hm.comp hv) hj), Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (k j hj) (hw j hj))

/-- Equation (1), preserving the coefficient one on both linear terms. -/
theorem product (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v)
    (h : Size (u - id) n a) (k : Size (v - id) n b) (hb : b ≤ 1) :
    Size (u ∘ v - id) n (b + a * (1 + cost n * b)) :=
  fun y => product_at hu hv (h _) (k y) hb

private theorem absorb {z A c : ℝ} (hA : 0 ≤ A) (hc : 1 ≤ c) (hs : 2 * c * A ≤ 1)
    (h : z ≤ A + c * A * max 1 z) : z ≤ 2 * c * A := by
  have ha := le_mul_of_one_le_left hA hc
  rcases le_total z 1 with hz | hz
  · rw [max_eq_left hz] at h
    linarith
  · rw [max_eq_right hz] at h
    have hq := mul_le_mul_of_nonneg_right hs (zero_le_one.trans hz)
    linarith

/-- Inverse bound using only pointwise lower-order control. The inverse map
is given with its regularity. No boundedness of its derivatives is assumed. -/
theorem inverse_at (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v)
    (he : Function.LeftInverse u v) (h : At (u - id) n (v x) a)
    (hs : 2 * cost n * a ≤ 1) :
    At (v - id) n x (2 * cost n * a) := by
  have heq : v - id = -((u - id) ∘ v) := by
    funext y
    simp [he y]
  have ha := h.nonneg
  intro i hi
  induction i using Nat.strong_induction_on
  rename_i i ih
  cases i with
  | zero =>
    have h0 := h.value
    rw [norm_iteratedFDeriv_zero, heq, Pi.neg_apply, norm_neg]
    have hk := le_mul_of_one_le_left ha (cost_ge n)
    exact h0.trans (by linarith)
  | succ i =>
    have H : At (v - id) (i+1) x (max 1 ‖iteratedFDeriv ℝ (i+1) (v - id) x‖) := by
      intro j hj
      obtain eq | lt := eq_or_lt_of_le hj
      · rw [eq]
        exact le_max_right _ _
      · exact ((ih j lt (by omega)).trans hs).trans (le_max_left _ _)
    have L : At (v - id) (i+1-1) x 1 := by
      intro j hj
      exact (ih j (by omega) (by omega)).trans hs
    have J := norm_jet_comp ((lower hu hi).sub contDiff_id)
      (lower hv hi) (h.mono hi le_rfl) H L
    apply absorb ha (cost_ge n) hs
    nth_rw 1 [heq]
    rw [iteratedFDeriv_neg_apply, norm_neg]
    refine J.trans (add_le_add_right ?_ _)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cost_mono hi) ha) H.nonneg

theorem inverse (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v)
    (he : Function.LeftInverse u v) (h : Size (u - id) n a)
    (hs : 2 * cost n * a ≤ 1) :
    Size (v - id) n (2 * cost n * a) :=
  fun _ => inverse_at hu hv he (h _) hs

/-- Pointwise version of the difference estimate, with the extra derivative
of a fixed chart required only on the convex region between the two inputs. -/
theorem drift_at_on (hf : ContDiff ℝ (n+1 : ℕ) f) (hg : ContDiff ℝ n g)
    {s : Set E} (hs : Convex ℝ s) (hx : x ∈ s) (hy : g x ∈ s)
    (h : ∀ z ∈ s, At (fderiv ℝ f) n z a)
    (k : At (g - id) n x b) (hb : b ≤ 1) :
    At (f ∘ g - f) n x ((cost n + 1) * a * b) := by
  have ha := (h _ hx).nonneg
  have hb0 := k.nonneg
  intro i hi
  have hi' : i < (n+1 : ℕ) := Nat.lt_succ_of_le hi
  have hf' := lower hf hi'.le
  have hg' := lower hg hi
  have hp : ∀ j, 1 ≤ j → j ≤ i → ‖iteratedFDeriv ℝ j f (g x)‖ ≤ a := by
    rintro (_ | j) hj hj'
    · omega
    rw [← norm_iteratedFDeriv_fderiv]
    exact h _ hy _ (by omega)
  have ht := composition_error hf' hg' ha hp (k.mono hi le_rfl) (k.mono (by omega) hb)
  have hD : Differentiable ℝ (iteratedFDeriv ℝ i f) :=
    hf.differentiable_iteratedFDeriv (by exact_mod_cast hi')
  have hL : ∀ z ∈ s, ‖fderiv ℝ (iteratedFDeriv ℝ i f) z‖ ≤ a := by
    intro z hz
    rw [norm_fderiv_iteratedFDeriv, ← norm_iteratedFDeriv_fderiv]
    exact h _ hz _ hi
  have hM := (hs.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hD z) hL hx hy).trans (mul_le_mul_of_nonneg_left k.value ha)
  rw [iteratedFDeriv_sub (hf'.comp hg') hf', Pi.sub_apply]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (iteratedFDeriv ℝ i f (g x)) _).trans
    ((add_le_add ht hM).trans ?_)
  calc
    _ ≤ cost n * a * b + a * b := add_le_add_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cost_mono hi) ha) hb0) _
    _ = _ := by ring

theorem drift_at (hf : ContDiff ℝ (n+1 : ℕ) f) (hg : ContDiff ℝ n g)
    (h : Size (fderiv ℝ f) n a) (k : At (g - id) n x b) (hb : b ≤ 1) :
    At (f ∘ g - f) n x ((cost n + 1) * a * b) :=
  drift_at_on hf hg convex_univ (Set.mem_univ x) (Set.mem_univ (g x)) (fun z _ => h z) k hb

theorem drift (hf : ContDiff ℝ (n+1 : ℕ) f) (hg : ContDiff ℝ n g)
    (h : Size (fderiv ℝ f) n a) (k : Size (g - id) n b) (hb : b ≤ 1) :
    Size (f ∘ g - f) n ((cost n + 1) * a * b) :=
  fun y => drift_at hf hg h (k y) hb

def conjCost (n : ℕ) (b c : ℝ) : ℝ :=
  n.factorial * (cost n + 1) * b * (c+1)^n

theorem conjCost_nonneg {c : ℝ} (n : ℕ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    0 ≤ conjCost n b c := by
  unfold conjCost
  have hk := cost_nonneg n
  positivity

omit [NormedSpace ℝ E] in
theorem conjugation_eq (he : Function.LeftInverse g v) (u : E → E) :
    g ∘ (id + u) ∘ v - id = (g ∘ (id + u) - g) ∘ v := by
  funext y
  simp [he y]

/-- Pointwise fixed-chart conjugation. The small jet is measured only at
the inverse image, independently of its support radius. -/
theorem conjugation {c : ℝ} (hg : ContDiff ℝ (n+1 : ℕ) g)
    (hv : ContDiff ℝ n v) (hu : ContDiff ℝ n u)
    (he : Function.LeftInverse g v) (h : Size (fderiv ℝ g) n b)
    (k : At (v - id) n x c) (q : At u n (v x) a) (ha : a ≤ 1) :
    At (g ∘ (id + u) ∘ v - id) n x (conjCost n b c * a) := by
  rw [conjugation_eq he]
  have hu' : ContDiff ℝ n (id + u) := contDiff_id.add hu
  have hg' := lower hg (Nat.le_succ n)
  have hD : ContDiff ℝ n (g ∘ (id + u) - g) := (hg'.comp hu').sub hg'
  have hq : At (id + u - id) n (v x) a := by rwa [add_sub_cancel_left]
  have ht := at_comp hD hv (drift_at hg hu' h hq ha) k
  exact ht.mono le_rfl (le_of_eq (by unfold conjCost; ring))

theorem conjugation_size {c : ℝ} (hg : ContDiff ℝ (n+1 : ℕ) g)
    (hv : ContDiff ℝ n v) (hu : ContDiff ℝ n u)
    (he : Function.LeftInverse g v) (h : Size (fderiv ℝ g) n b)
    (k : Size (v - id) n c) (q : Size u n a) (ha : a ≤ 1) :
    Size (g ∘ (id + u) ∘ v - id) n (conjCost n b c * a) :=
  fun y => conjugation hg hv hu he h (k y) (q _) ha

end Critical.Calculus

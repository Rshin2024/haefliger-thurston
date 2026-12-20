import Orbit.Base

/-! First-order Taylor bounds for controlled maps in the ambient dimension. -/
noncomputable section
namespace HTOrbit.P.ActorMesh
open Metric Set
open scoped ContDiff

variable {d : Shape}

abbrev N (d : Shape) : ℝ := (d.n : ℝ)

def jet (g : D d) (x : E d) : Option (I d) → E d
  | none => g x
  | some i => fderiv ℝ (g : E d → E d) x (basis i)

/-- A common coordinate bound for values and first partials on the probe ball. -/
theorem probe_jbound {C R : ℝ} (hC : 1 ≤ C) (hR : 1 ≤ R) {g : D d} (hg : ctrl C g)
    {x : E d} (hx : x ∈ closedBall (0 : E d) R) (a : Option (I d)) (j : I d) :
    |jet g x a j| ≤ C + R + 1 := by
  rw [← Real.norm_eq_abs]
  refine (PiLp.norm_apply_le (jet g x a) j).trans ?_
  cases a with
  | none =>
    change ‖g x‖ ≤ C + R + 1
    have hdisp : ‖g x - x‖ ≤ C := (hg.1.size x).value
    have hx' : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hx
    calc
      ‖g x‖ = ‖g x - x + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖g x - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ C + R := add_le_add hdisp hx'
      _ ≤ C + R + 1 := le_add_of_nonneg_right zero_le_one
  | some i =>
    let L := fderiv ℝ (g : E d → E d) x
    have hL : ‖L‖ ≤ C + 1 := by
      have h := Critical.Calculus.positive_jet hg.1.regular (hg.1.size x) 1 le_rfl
        (Nat.succ_le_succ (Nat.zero_le d.d))
      rwa [norm_iteratedFDeriv_one, pow_one] at h
    have hb : ‖basis i‖ ≤ 1 := by simp [basis]
    change ‖L (basis i)‖ ≤ C + R + 1
    calc
      ‖L (basis i)‖ ≤ ‖L‖ * ‖basis i‖ := L.le_opNorm _
      _ ≤ (C + 1) * 1 :=
        mul_le_mul hL hb (norm_nonneg _) (add_nonneg (zero_le_one.trans hC) zero_le_one)
      _ = C + 1 := mul_one _
      _ ≤ C + R + 1 := add_le_add (le_add_of_nonneg_right (zero_le_one.trans hR)) le_rfl

/-- The derivative of a controlled probe is Lipschitz with the displacement bound. -/
theorem probe_deriv {C : ℝ} {g : D d} (hg : ctrl C g) (x y : E d) :
    ‖fderiv ℝ (g : E d → E d) x - fderiv ℝ (g : E d → E d) y‖ ≤ C * dist x y := by
  have hr : 2 ≤ d.d + 1 := Nat.succ_le_succ d.hd
  have hd := hg.1.regular.differentiable (by simp)
  have h₁ : ContDiff ℝ 1 (fderiv ℝ ((g : E d → E d) - id)) :=
    ((Critical.Calculus.lower hg.1.regular hr).sub contDiff_id).fderiv_right (by norm_num)
  have h₂ (z : E d) : ‖fderiv ℝ (fderiv ℝ ((g : E d → E d) - id)) z‖ ≤ C :=
    (Critical.Calculus.size_mono hg.1.size hr le_rfl z).next.next.value
  have h := (convex_univ (𝕜 := ℝ) (E := E d)).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => h₁.differentiable (by simp) u) (fun u _ => h₂ u) (mem_univ y) (mem_univ x)
  rw [fderiv_sub (hd x) differentiableAt_id, fderiv_sub (hd y) differentiableAt_id,
    fderiv_id, fderiv_id, sub_sub_sub_cancel_right, ← dist_eq_norm x y] at h
  exact h

/-- The first-order expansion on a probe cell has a uniform quadratic error. -/
theorem probe_taylor {C : ℝ} {g : D d} (hg : ctrl C g) (x y : E d) :
    ‖g x - g y - (fderiv ℝ (g : E d → E d) y) (x - y)‖ ≤ C * dist x y ^ 2 := by
  have hd := hg.1.regular.differentiable (by simp)
  have hb (z : E d) (hz : z ∈ closedBall y (dist x y)) :
      ‖fderiv ℝ (g : E d → E d) z - fderiv ℝ (g : E d → E d) y‖ ≤ C * dist x y :=
    (probe_deriv hg z y).trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) hg.1.nonneg)
  have h := (convex_closedBall y (dist x y)).norm_image_sub_le_of_norm_fderiv_le'
    (fun z _ => hd z) hb (mem_closedBall_self dist_nonneg) (mem_closedBall.mpr le_rfl)
  rwa [← dist_eq_norm x y, mul_assoc, ← sq] at h

private lemma jet_expand (v : E d) : v = ∑ i : I d, v i • basis i := by
  have hv := (PiLp.basisFun 2 ℝ (I d)).sum_repr v
  simp only [PiLp.basisFun_repr, PiLp.basisFun_apply] at hv
  exact hv.symm

private lemma jet_coord_bound {v : E d} {η : ℝ} (h : ∀ i : I d, |v i| ≤ η) :
    ‖v‖ ≤ N d * η := by
  rw [jet_expand v]
  calc
    _ ≤ ∑ i : I d, ‖v i • basis i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : I d, η := Finset.sum_le_sum fun i _ => by
      simpa [norm_smul, basis, Real.norm_eq_abs] using h i
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]

private lemma jet_linear_bound {L : Matrix d} {η : ℝ} (he : 0 ≤ η)
    (h : ∀ i : I d, ‖L (basis i)‖ ≤ N d * η) : ‖L‖ ≤ (N d)^2 * η := by
  refine L.opNorm_le_bound (mul_nonneg (sq_nonneg _) he) ?_
  intro v
  have hv : L v = ∑ i : I d, v i • L (basis i) := by
    simpa only [map_sum, map_smul] using congrArg L (jet_expand v)
  rw [hv]
  calc
    _ ≤ ∑ i : I d, ‖v i • L (basis i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : I d, ‖v‖ * (N d * η) := Finset.sum_le_sum fun i _ => by
      rw [norm_smul]
      exact mul_le_mul (PiLp.norm_apply_le v i) (h i) (norm_nonneg _) (norm_nonneg _)
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fin]
      unfold N
      ring

/-- Two Taylor remainders and the sampled first jet control both errors on a cell. -/
theorem probe_est {C η : ℝ} {g h : D d} (hg : ctrl C g) (hh : ctrl C h)
    (x y : E d) (he : 0 ≤ η)
    (close : ∀ a : Option (I d), ∀ j : I d, |jet g y a j - jet h y a j| ≤ η) :
    dist (g x) (h x) ≤ 2*C*dist x y ^ 2 + N d*η + (N d)^2*η*dist x y ∧
    ‖fderiv ℝ (g : E d → E d) x - fderiv ℝ (h : E d → E d) x‖ ≤
      2*C*dist x y + (N d)^2*η := by
  let L := fderiv ℝ (g : E d → E d) y - fderiv ℝ (h : E d → E d) y
  have hcol (i : I d) : ‖L (basis i)‖ ≤ N d * η :=
    jet_coord_bound (v := L (basis i)) (close (some i))
  have hL : ‖L‖ ≤ (N d)^2 * η := jet_linear_bound he hcol
  constructor
  · let R (f : D d) := f x - f y - fderiv ℝ (f : E d → E d) y (x - y)
    have hval : ‖g y - h y‖ ≤ N d * η :=
      jet_coord_bound (v := g y - h y) (close none)
    have hlin : ‖L (x - y)‖ ≤ (N d)^2 * η * dist x y := by
      rw [dist_eq_norm]
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    have hrem : ‖R g - R h‖ ≤ 2 * C * dist x y ^ 2 := by
      refine (norm_sub_le _ _).trans ?_
      exact (add_le_add (probe_taylor hg x y) (probe_taylor hh x y)).trans (le_of_eq (by ring))
    have split : g x - h x = R g - R h + (g y - h y) + L (x - y) := by
      dsimp only [R, L]
      rw [sub_apply]
      abel
    rw [dist_eq_norm (g x) (h x), split]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add hrem hval)) hlin)
  · have split :
        fderiv ℝ (g : E d → E d) x - fderiv ℝ (h : E d → E d) x =
          (fderiv ℝ (g : E d → E d) x - fderiv ℝ (g : E d → E d) y) -
          (fderiv ℝ (h : E d → E d) x - fderiv ℝ (h : E d → E d) y) + L := by
      dsimp only [L]
      abel
    rw [split]
    refine (norm_add_le _ _).trans (add_le_add ?_ hL)
    refine (norm_sub_le _ _).trans ?_
    exact (add_le_add (probe_deriv hg x y) (probe_deriv hh x y)).trans (le_of_eq (by ring))

end HTOrbit.P.ActorMesh

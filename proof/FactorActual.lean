import FactorIdentify
import FactorTransport
import FactorPatchError

/-!
# Pointwise estimate on the actual Euclidean partial products

All r-th derivatives are read from the smooth maps. The remainder
contains only the two explicitly identified lower-order expressions
per fragment. The coefficient of the principal sum is unchanged.
-/

noncomputable section
namespace HaefligerThurston.Factor.Geometry.Data
open Coordinates Partitions
open scoped ContDiff

variable {I : Type*} [Fintype I] [DecidableEq I]
  {a : Atlas (Space I)} {δ η ε : ℝ} {g : Space I → Space I}
  (b : Data a δ η ε g)

def impArray (r : ℕ) (i : Fin a.m) (x : Space I) : Level I r :=
  WithLp.toLp 2 (fun u => b.implicitLower i x (axes u))

def expArray (r : ℕ) (i : Fin a.m) (x : Space I) : Level I r :=
  WithLp.toLp 2 (fun u => b.explicitLower i x (axes u))

def topArray (r : ℕ) (i : Fin a.m) (x : Space I) : Level I r :=
  evalArray (iteratedFDeriv ℝ r g (b.T i x)) (fderiv ℝ (b.T i) x)

def lower (r : ℕ) (x : Space I) :=
  2^a.m * ∑ i, 2 * (‖b.impArray r i x‖ + ‖b.expArray r i x‖)

def major (C : ℝ) (r : ℕ) (x : Space I) :=
  (1+δ) * ((1+C*δ^2)/(1+δ))^r *
    ∑ i, (a.ρ i (b.T i x) + inflation a.m * (4*ε)) * ‖components I g r (b.T i x)‖

variable {r : ℕ}

lemma imp_block (hr : 1 < r) (i : Fin a.m) (x : Space I) :
    b.Qtop (Fin r → I) i x (components I (b.T i) r x) =
      (1+δ)⁻¹ • components I (b.Φ i.val) r x -
      a.ψ i.val (b.T i x) • b.topArray r i x - b.impArray r i x := by
  apply PiLp.ext
  intro u
  simp only [Qtop, onBlocks_apply, components_apply (b.T_smooth i).1,
    components_apply (b.product_smooth i.val).1, PiLp.sub_apply, PiLp.smul_apply]
  exact b.implicit_transport i hr x (axes u)

lemma exp_block (i : Fin a.m) (x : Space I) :
    components I (b.Φ (i.val+1)) r x =
      components I (b.Φ i.val) r x + (1+δ) •
        (a.ρ i (b.T i x) • b.topArray r i x +
          b.Ftop (Fin r → I) i x (components I (b.T i) r x) + b.expArray r i x) := by
  apply PiLp.ext
  intro u
  simp only [Ftop, onBlocks_apply, components_apply (b.T_smooth i).1,
    components_apply (b.product_smooth i.val).1, components_apply (b.product_smooth (i.val+1)).1,
    PiLp.add_apply, PiLp.smul_apply]
  exact b.explicit_transport i x (axes u)

lemma lower_nn (r : ℕ) (x : Space I) : 0 ≤ b.lower r x := by unfold lower; positivity

lemma top_control {C : ℝ} (hc : rate (2*a.m+1)*ε ≤ C*δ^2) (i : Fin a.m) (x : Space I) :
    ‖b.topArray r i x‖ ≤ ((1+C*δ^2)/(1+δ))^r * ‖components I g r (b.T i x)‖ := by
  have hd := b.δpos
  apply (Coordinates.pullback_bound b.smooth _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (b.derivative_bound i x).trans (div_le_div_of_nonneg_right
    (add_le_add le_rfl hc) (by positivity))

lemma initial_zero (hr : 1 < r) (x : Space I) : components I (b.Φ 0) r x = 0 := by
  apply PiLp.ext
  intro u
  rw [components_apply (b.product_smooth 0).1]
  exact id_zero hr _ _

lemma step_bound (hr : 1 < r) (he : ε ≤ 1/4) (i : Fin a.m) (x : Space I) :
    ‖components I (b.Φ (i.val+1)) r x‖ ≤ (1+4*ε)*‖components I (b.Φ i.val) r x‖ +
      (1+δ)*(a.ρ i (b.T i x)+4*ε)*‖b.topArray r i x‖ +
      2*(‖b.impArray r i x‖ + ‖b.expArray r i x‖) := by
  have hd := b.δpos
  have hε := b.εpos
  exact patch_step_error (by positivity : 0 < 1+δ) (by linarith [b.δsmall])
    (a.nonneg _ _) (a.ψ_bounds _ _) (by positivity : 0 ≤ 4*ε) (by linarith)
    ((b.Ftop_upper (Fin r → I) i x).trans (by linarith)) (b.Qtop_lower _ i x)
    (b.imp_block hr i x) (b.exp_block i x)

theorem pointwise (hr : 1 < r) (he : ε ≤ 1/4) {C : ℝ}
    (hc : rate (2*a.m+1)*ε ≤ C*δ^2) (x : Space I) :
    ‖components I (b.Φ a.m) r x‖ ≤ b.major C r x + b.lower r x := by
  have hd := b.δpos
  have hε := b.εpos
  have hρ (i : Fin a.m) : a.ρ i (b.T i x) ≤ 1 :=
    (Finset.single_le_sum (f := fun j => a.ρ j (b.T i x)) (fun j _ => a.nonneg j _)
      (Finset.mem_univ i)).trans (a.total _)
  have hz : ‖components I (b.Φ 0) r x‖ = 0 := by rw [b.initial_zero hr,norm_zero]
  have h := patch_chain_error (by positivity : 0 ≤ 1+δ)
    (by positivity : 0 ≤ 4*ε) (by linarith) (fun j => ‖components I (b.Φ j) r x‖)
    hz a.m (fun i => a.ρ i (b.T i x)) (fun i => ‖b.topArray r i x‖)
    (fun i => 2*(‖b.impArray r i x‖ + ‖b.expArray r i x‖)) hρ
    (fun _ => norm_nonneg _) (fun _ => by positivity) (fun i => b.step_bound hr he i x)
  apply h.trans
  apply add_le_add_left
  unfold major
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm (((1+C*δ^2)/(1+δ))^r)]
  have hi := zero_le_one.trans (inflation_one a.m)
  exact mul_le_mul_of_nonneg_left (b.top_control hc i x) (add_nonneg (a.nonneg ..) (by positivity))

end HaefligerThurston.Factor.Geometry.Data

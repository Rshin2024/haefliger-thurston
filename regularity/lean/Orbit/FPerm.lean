import Orbit.Base
import FiniteCritical.PackInverse

/-! Vector perturbations and isometric scalar displacements in the ambient dimension. -/

noncomputable section
namespace HTOrbit.F
open Metric FiniteOrderTools

variable {d : Shape}

/-- Multiplying a scalar field by a fixed unit direction preserves its jet bounds. -/
theorem smul_size (u : Scalar d) (θ : E d) (a : ℝ)
    (hu : ContDiff ℝ (d.d+1) u) (ht : ‖θ‖ = 1) (hs : Rapid.Size u (d.d+1) a) :
    Rapid.Size (fun y => u y • θ) (d.d+1) a := by
  let L : ℝ →ₗᵢ[ℝ] E d :=
    { toLinearMap := (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight θ
      norm_map' := by
        intro t
        change ‖t • θ‖ = ‖t‖
        rw [norm_smul, ht, mul_one] }
  intro y k hk
  change ‖iteratedFDeriv ℝ k (L ∘ u) y‖ ≤ a
  rw [L.norm_iteratedFDeriv_comp_left hu.contDiffAt (by exact_mod_cast hk)]
  exact hs y k hk

/-- A small vector displacement gives a supported permutation with controlled inverse. -/
theorem small_perm (v : E d → E d) (x : E d) (r a : ℝ)
    (hv : ContDiff ℝ (d.d+1) v) (hs : Rapid.Size v (d.d+1) a)
    (hc : 2 * Critical.Calculus.cost (d.d+1) * a ≤ 1) (ha : a ≤ 1/4)
    (ho : ∀ y, y ∉ closedBall x r → v y = 0) :
    ∃ f : D d, (∀ y, f y = y + v y) ∧
      Critical.Small (d.d+1) (‖x‖+r) a f ∧ Critical.Shift.Supported (closedBall x r) f ∧
      Critical.Small (d.d+1) (‖x‖+r) (2 * Critical.Calculus.cost (d.d+1) * a) f⁻¹ := by
  obtain ⟨f, hdisp, hf, hfi⟩ := Critical.Pack.small_perm (r := d.d+1)
    (by omega) (by simpa only [Nat.cast_add, Nat.cast_one] using hv) hs
    (ha.trans_lt (by norm_num))
  have hval (y : E d) : f y = y + v y := by
    rw [Critical.Pack.perm_eq_add_disp f y, hdisp]
  have hsupp : Critical.Shift.Supported (closedBall x r) f := by
    intro y hy
    rw [hval, ho y hy, add_zero]
  have sub : closedBall x r ⊆ closedBall (0 : E d) (‖x‖+r) := by
    intro y hy
    rw [mem_closedBall, add_comm]
    exact (dist_triangle y x 0).trans (add_le_add (mem_closedBall.mp hy) (dist_zero_right x).le)
  have hsmall : Critical.Small (d.d+1) (‖x‖+r) a f :=
    ⟨hsupp.mono sub, hf, hfi, by
      change Rapid.Size (Critical.Pack.disp f) (d.d+1) a
      rwa [hdisp]⟩
  exact ⟨f, hval, hsmall, hsupp, hsmall.inv hc⟩

end HTOrbit.F


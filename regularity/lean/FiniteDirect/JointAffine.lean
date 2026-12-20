import FiniteDirect.JointSquare
import FiniteDirect.JointAlgebra

/-!
# A local additive law proved by one affine triangle

The three ordered vertices are 1, h, g*h. Passing along the first face
uses the transport from h to g*h, so its edge is precisely g.
-/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.JointOne

open Equiv Metric Set
open scoped ContDiff unitInterval
open FiniteDirect Critical Critical.Component.Square
open FiniteOrderTools.Rapid

variable {n : ℕ} {g h : Perm (E n)} {R : ℝ}

def productField (g h : Perm (E n)) (s : I × I) : E n → E n :=
  ((s.2:ℝ) - (s.1:ℝ)) • Pack.disp h + (s.1:ℝ) • Pack.disp (g*h)

omit [Regularity] in
theorem product_right (g h : Perm (E n)) (s : I) (x : E n) :
    x + productField g h (s,1) x = h x + (s:ℝ) • (g (h x) - h x) := by
  change x + ((1-(s:ℝ)) • (h x-x) + (s:ℝ) • (g (h x)-x)) = _
  module

omit [Regularity] in
theorem product_diag (g h : Perm (E n)) (s : I) (x : E n) :
    x + productField g h (s,s) x = x + (s:ℝ) • ((g*h) x - x) := by
  simp [productField,Pack.disp]

omit [Regularity] in
theorem product_left (g h : Perm (E n)) (s : I) (x : E n) :
    x + productField g h (0,s) x = x + (s:ℝ) • (h x - x) := by
  change x + (((s:ℝ)-0) • (h x-x) + (0:ℝ) • (g (h x)-x)) = _
  simp

theorem affine_triangle [NeZero n] (hh : Small order R (1/4) h)
    (hgh : Small order R (1/4) (g*h)) :
    ∃ z : Simplex n 2, Affine (facet z 0) g ∧ Affine (facet z 1) (g*h) ∧
      Affine (facet z 2) h := by
  have dh : ContDiff ℝ order (Pack.disp h) := hh.regular.sub contDiff_id
  have dgh : ContDiff ℝ order (Pack.disp (g*h)) := hgh.regular.sub contDiff_id
  have hj : LocalJoint order (productField g h ∘ triangle) :=
    field_add (field_smul (field_const dh)
      (fun x => value second x - value first x)
      ((weight second).contDiff.sub (weight first).contDiff) (fun _ => rfl))
      (scale_field (field_const dgh) first)
  have hs (t : Δ 2) (x : E n) (hx : x ∉ closedBall (0:E n) R) :
      (productField g h ∘ triangle) t x = 0 := by
    change (value second t - value first t) • (h x-x) +
      value first t • ((g*h) x-x) = 0
    rw [hh.supp _ hx,hgh.supp _ hx,sub_self,smul_zero,smul_zero,add_zero]
  have hb (t : Δ 2) : Size ((productField g h ∘ triangle) t) order (1/4+1/4) := by
    obtain ⟨h₁,h₂⟩ := value_bounds first t
    obtain ⟨h₃,h₄⟩ := value_bounds second t
    have h' : |value second t - value first t| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    have h'' : |value first t| ≤ 1 := by rwa [abs_of_nonneg h₁]
    have da : ContDiff ℝ order ((value second t - value first t) • Pack.disp h) :=
      dh.const_smul (value second t - value first t)
    have db : ContDiff ℝ order (value first t • Pack.disp (g*h)) :=
      dgh.const_smul (value first t)
    exact sum_size da db (scaled_abs dh hh.size h') (scaled_abs dgh hgh.size h'')
  obtain ⟨z,hz⟩ := realize_joint hj hs (by norm_num : (1:ℝ)/4 + 1/4 < 1) hb
  refine ⟨z,?_,?_,?_⟩
  · intro t x
    obtain ⟨y,rfl⟩ := h.surjective x
    have e := side_zero hz t y
    rw [product_right,product_right] at e
    simpa only [show ((0:I):ℝ) = 0 from rfl, zero_smul,add_zero] using e
  · intro t x
    have e := side_one hz t x
    rw [product_diag,product_diag] at e
    simpa only [show ((0:I):ℝ) = 0 from rfl, zero_smul,add_zero] using e
  · intro t x
    have e := side_two hz t x
    rw [product_left,product_left] at e
    simpa only [show ((0:I):ℝ) = 0 from rfl, zero_smul,add_zero] using e

theorem score_add [NeZero n] {M : Type*} [AddCommGroup M] {f : Simplex n 1 → M}
    (hf : TriangleLaw f) : LocalAdd order (score f) := by
  intro R g h hh hgh
  obtain ⟨z,h₀,h₁,h₂⟩ := affine_triangle hh hgh
  rw [score_eq f h₀,score_eq f h₁,score_eq f h₂]
  have e : f (facet z 0) - f (facet z 1) + f (facet z 2) = 0 := hf z
  exact sub_eq_zero.mp (by rw [← neg_eq_zero,← e]; abel)

end FiniteTransport.JointOne

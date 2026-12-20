import FiniteDirect.JointFields

/-!
# The coordinate triangle and realization of its displacement fields
-/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.JointOne

open Equiv Metric Set
open scoped ContDiff unitInterval
open FiniteDirect Critical Critical.Component.Square
open FiniteOrderTools.Rapid

variable {k n : ℕ} {a R : ℝ}

/-- Small displacements give actual transports with joint regularity
of their two endpoint arguments, including all boundary points. -/
theorem realize_joint [NeZero n] {u : Δ k → E n → E n}
    (hu : LocalJoint order u) (hs : ∀ t, ∀ x ∉ closedBall (0:E n) R, u t x = 0)
    (ha : a < 1) (hb : ∀ t, Size (u t) order a) :
    ∃ z : Simplex n k, Presents z u := by
  obtain ⟨p,hp,_,he⟩ := Component.realize order_ge_one ha hu.jets hs hb
  have map_eq (t : Δ k) (x : E n) : p t x = x + u t x := by
    rw [Pack.perm_eq_add_disp,he]
  have hj : Joint p := by
    have h : (fun t => (p t : E n → E n)) = fun t => (id:E n → E n) + u t :=
      funext fun t => funext (map_eq t)
    unfold Joint
    rw [h]
    exact field_add (field_const contDiff_id) hu
  refine ⟨⟨_,hj.valid hp⟩,?_⟩
  intro s t x
  rw [← map_eq,← map_eq]
  exact congrArg (p t) ((p s).symm_apply_apply x)

def proj (f : Fin 3 → Fin 2) : Δ 2 → Δ 1 := stdSimplex.map f
def param (f : Fin 3 → Fin 2) : Parameters 2 →L[ℝ] Parameters 1 :=
  (FunOnFinite.linearMap ℝ ℝ f).toContinuousLinearMap

def value (f : Fin 3 → Fin 2) (x : Δ 2) : ℝ := (time (proj f x) : ℝ)
def weight (f : Fin 3 → Fin 2) : Parameters 2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R:=ℝ) (1:Fin 2)).comp (param f)

omit [Regularity] in
theorem value_eq (f : Fin 3 → Fin 2) (x : Δ 2) : weight f x.val = value f x := rfl

omit [Regularity] in
theorem value_bounds (f : Fin 3 → Fin 2) (x : Δ 2) : value f x ∈ I :=
  (time (proj f x)).property

theorem proj_pull {u : Δ 1 → E n → E n} (hu : LocalJoint order u)
    (f : Fin 3 → Fin 2) : LocalJoint order (u ∘ proj f) :=
  field_pull hu (proj f) (param f).contDiff (fun _ => rfl)

theorem scale_field {u : Δ 2 → E n → E n} (hu : LocalJoint order u)
    (f : Fin 3 → Fin 2) : LocalJoint order (fun x => value f x • u x) :=
  field_smul hu _ (weight f).contDiff (value_eq f)

theorem scaled_abs {u : E n → E n} (hu : ContDiff ℝ order u)
    (hb : Size u order a) {t : ℝ} (ht : |t| ≤ 1) : Size (t • u) order a := by
  intro x i hi
  rw [iteratedFDeriv_const_smul_apply (Calculus.lower hu hi).contDiffAt,
    norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht).trans (hb x _ hi)

theorem sum_size {u v : E n → E n} (hu : ContDiff ℝ order u)
    (hv : ContDiff ℝ order v) (hb : Size u order a) (hc : Size v order a) :
    Size (u+v) order (a+a) := by
  intro x i hi
  rw [iteratedFDeriv_add (Calculus.lower hu hi) (Calculus.lower hv hi),Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (hb x i hi) (hc x i hi))


abbrev facet (z : Simplex n 2) (i : Fin 3) : Simplex n 1 := take i.succAbove z

variable {H : I × I → E n → E n} {z : Simplex n 2}

theorem side_zero (h : Presents z (H ∘ triangle)) (t : Δ 1) (x : E n) :
    (facet z 0).val base t (x + H (0,1) x) = x + H (time t,1) x := by
  have e := h (Component.Square.insert 0 base) (Component.Square.insert 0 t) x
  simp only [Function.comp_apply,face0] at e
  exact e

theorem side_one (h : Presents z (H ∘ triangle)) (t : Δ 1) (x : E n) :
    (facet z 1).val base t (x + H (0,0) x) = x + H (time t,time t) x := by
  have e := h (Component.Square.insert 1 base) (Component.Square.insert 1 t) x
  simp only [Function.comp_apply,face1] at e
  exact e

theorem side_two (h : Presents z (H ∘ triangle)) (t : Δ 1) (x : E n) :
    (facet z 2).val base t (x + H (0,0) x) = x + H (0,time t) x := by
  have e := h (Component.Square.insert 2 base) (Component.Square.insert 2 t) x
  simp only [Function.comp_apply,face2] at e
  exact e

end FiniteTransport.JointOne

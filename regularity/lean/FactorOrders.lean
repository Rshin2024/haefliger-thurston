import FactorSeparation
import FactorTensor

/-!
# Ordered derivatives recover the homogeneous tensor norm

The norm convention is expressed by one isometry identity at each
level. The full list of ordered directional derivatives then gives
the higher homogeneous seminorm with exactly the prescribed multiplicities.
-/

noncomputable section
namespace HaefligerThurston.Factor
open MeasureTheory Set Metric
open scoped ContDiff

namespace Kernel
variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma append_direction (t : List X) (v : X) (f : X → E) :
    derivatives (t ++ [v]) f = derivatives t (dir v f) := by
  induction t with
  | nil => rfl
  | cons w t ih => rw [List.cons_append, derivatives, ih, derivatives]

lemma linear_derivatives (L : E →L[ℝ] F) {f : X → E} (hf : ContDiff ℝ ∞ f)
    (t : List X) : derivatives t (L ∘ f) = L ∘ derivatives t f := by
  induction t with
  | nil => rfl
  | cons v t ih =>
    rw [derivatives, ih, derivatives]
    funext x
    have he := L.hasFDerivAt.comp x
      (((derivatives_cont hf t).differentiable (by simp) x).hasFDerivAt)
    rw [dir, he.fderiv]
    rfl

end Kernel

namespace Jets
open Kernel

variable {X I : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype I]
  {V : ℕ → Type*} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
  {D : ∀ k, V (k+1) →L[ℝ] X →L[ℝ] V k} {B : Set X}

def dirs (e : I → X) : (j : ℕ) → (Fin j → I) → List X
  | 0, _ => []
  | j+1, u => dirs e j (Fin.tail u) ++ [e (u 0)]

omit [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X] in
lemma dirs_length (e : I → X) (j : ℕ) (u : Fin j → I) :
    (dirs e j u).length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [dirs,ih]

/-- Exactly the ordered Euclidean tensor norm identity. -/
def Ordered (D : ∀ k, V (k+1) →L[ℝ] X →L[ℝ] V k) (e : I → X) :=
  ∀ k (z : V (k+1)), (∑ i, ‖D k z (e i)‖^2) = ‖z‖^2

omit [Fintype I] in
lemma dir_component (h : sections D B) (k : ℕ) (v : X) (t : List X) (x : X) :
    derivatives t (dir v (h.val k)) x =
      D k (derivatives t (h.val (k+1)) x) v := by
  let L := (ContinuousLinearMap.apply ℝ (V k) v).comp (D k)
  have he : dir v (h.val k) = L ∘ (h.val (k+1)) := by
    funext y
    rw [dir, (derivative h k y).fderiv]
    rfl
  rw [he, linear_derivatives L (smooth h _)]
  rfl

variable {e : I → X}

theorem ordered_sum (he : Ordered D e) (h : sections D B) (k j : ℕ) (x : X) :
    (∑ u : Fin j → I, ‖derivatives (dirs e j u) (h.val k) x‖^2) =
      ‖h.val (k+j) x‖^2 := by
  induction j generalizing k with
  | zero => simp [dirs, derivatives]
  | succ j ih =>
    rw [split_index]
    simp only [dirs, Fin.tail_cons, Fin.cons_zero, append_direction, dir_component]
    rw [Finset.sum_comm]
    simp_rw [he k]
    rw [ih, show k+1+j=k+(j+1) by omega]

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]

theorem ordered_integral (he : Ordered D e) (hB : IsCompact B)
    (h : sections D B) (k j : ℕ) :
    (∑ u : Fin j → I, ∫ x, ‖derivatives (dirs e j u) (h.val k) x‖^2 ∂μ) =
      (homogeneous μ hB (k+j) h)^2 := by
  have hi : ∀ u : Fin j → I, Integrable
      (fun x => ‖derivatives (dirs e j u) (h.val k) x‖^2) μ := by
    intro u
    have hc := (derivatives_cont (smooth h k) (dirs e j u)).continuous
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      ((derivatives_support (compact_component hB h k) (dirs e j u)).comp_left
        (g := fun y => ‖y‖^2) (by simp))
  rw [← integral_finsetSum _ (fun u _ => hi u), homogeneous_sq]
  exact integral_congr_ae (Filter.Eventually.of_forall (ordered_sum he h k j))

end Jets
end HaefligerThurston.Factor

import MotionPositive

/-! Remove the linear part of an actor on the left, in the original
Euclidean spaces, before using the strip coordinates. -/
noncomputable section
namespace HaefligerThurston.Motion
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped ContDiff RealInnerProductSpace
variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E → F} {u : I → E → E} {a : Weight I} {n : ℕ} {b c : ℝ}

open Smooth Fourier Fourier.Slot
open Module
variable {ι : Type} [Fintype ι]


variable {o : ι} {q : Charts I (Space ι) F}

variable {q' : Charts I (Space ι) F} {e : Space ι ≃L[ℝ] ℝ × F}
    {L : I → Space ι ≃L[ℝ] Space ι}

namespace Arrow
open Fourier.Vertical
variable {X Y : Stage ι I} {r p : ℕ} (u : Actor a X Y r)

def value (u : Actor a X Y r) (i : I) := u.g i (AffinePlot.last r)
def shift (u : Actor a X Y r) (i : I) := (u.L i).symm ∘ offsetAt u.L u.g i

lemma value_eq (i : I) (z : Space ι) :
    value u i z = u.L i (z + shift u i z) := by
  rw [map_add,shift,Function.comp_apply,ContinuousLinearEquiv.apply_symm_apply,
    offsetAt,add_sub_cancel]
  rfl

lemma norms : ∃ C : ℝ, 0≤C ∧ ∀ i, ‖(u.L i).toContinuousLinearMap‖ ≤ C ∧
    ‖(u.L i).symm.toContinuousLinearMap‖ ≤ C := by
  obtain ⟨b,h⟩ := u.regular.bounded
  exact ⟨max b 0,le_max_right _ _,fun i =>
    ⟨(h i).1.trans (le_max_left ..),(h i).2.trans (le_max_left ..)⟩⟩

lemma offset : Bounded (offsetAt u.L u.g) := by
  obtain ⟨a,b⟩ := u.regular.direct
  refine ⟨a,?_⟩
  intro n
  obtain ⟨c,w⟩ := b n
  exact ⟨max c 0,le_max_right _ _,
    fun i => Gauge.resize (w i) le_rfl (le_max_left _ _)⟩

lemma bounded : Bounded (shift u) := by
  obtain ⟨b,c,v⟩ := norms u
  exact (offset u).post (L:=fun i => (u.L i).symm.toContinuousLinearMap) c (fun i => (v i).2)

variable {u}
lemma preserves (h : u.Placement) (i : I) : 0 < det (u.L i) := by
  let v := shift u i
  have hv := (bounded u).smooth i
  have e : ⇑(value u i) = u.L i ∘ (id+v) := funext (value_eq _ _)
  have g : 0 < (fderiv ℝ (⇑(value u i)) 0).det := h.positive i _ _
  have w : ContDiff ℝ ∞ (id+v) := contDiff_id.add hv
  rw [e,AffinePlot.Sheets.det_product (u.L i).contDiff w] at g
  have p := pos_of_mul_pos_left g (positive hv (h.small i) _).le
  change 0 < (fderiv ℝ (u.L i).toContinuousLinearMap (0 + v 0)).det at p
  rw [ContinuousLinearMap.fderiv] at p
  exact p

end Arrow
end HaefligerThurston.Motion

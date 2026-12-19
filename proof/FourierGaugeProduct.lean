import FourierGaugeDifference
/-!
# A common linear estimate for vertex and joint product variations
-/
noncomputable section
namespace HaefligerThurston.Fourier.Gauge
open Rapid
open scoped Topology ContDiff NNReal

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n m k r j : ℕ} {a b c d C : ℝ} {f : E → F} {x y : E → E}

lemma resize {i j : ℕ} (h : Size f i a) (le : j≤ i) (h' : a≤b) : Size f j b :=
  fun z => (h z).mono le h'

def joinCost (r : ℕ) (a b : ℝ) :=
  b + price r b (a+b+1) + variation a (a+b+1) r * b

lemma join_ge (ha : 0≤a) (hb : 0≤b) (r : ℕ) : b ≤ joinCost r a b := by
  have hx : 0≤a+b+1 := by positivity
  exact (le_add_of_nonneg_right (price_nn hb hx r)).trans
    (le_add_of_nonneg_right (mul_nonneg (ha.trans (variation_le ha hx r)) hb))

def delta (f u w : E→F) (x y : E→E) :=
  w + u ∘ (x+id) + (f ∘ (x+id) - f ∘ (y+id))

lemma delta_smooth {u w : E→F}
    (hf : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y) : ContDiff ℝ ∞ (delta f u w x y) :=
  (hw.add (hu.comp (hx.add contDiff_id))).add
    ((hf.comp (hx.add contDiff_id)).sub (hf.comp (hy.add contDiff_id)))

theorem delta_size {u w : E→F}
    (hf : ContDiff ℝ ∞ f) (hu : ContDiff ℝ ∞ u) (hw : ContDiff ℝ ∞ w)
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (sa : Size f (r+1) a) (sb : Size u r (d*b)) (sw : Size w r (d*b))
    (sx : Size x (r+1) (a+b)) (sy : Size y (r+1) (a+b))
    (se : Size (x-y) r (d*b)) :
    Size (delta f u w x y) r (d*joinCost r a b) := by
  have s₀ := shift_bound hx sx
  have s₁ := shift_bound hy sy
  have v : 1≤a+b+1 := le_add_of_nonneg_left (sx 0).nonneg
  have e : Size ((x+id)-(y+id)) r (d*b) := by rw [add_sub_add_right_eq_sub];exact se
  have h := difference hf (hx.add contDiff_id) (hy.add contDiff_id) v sa s₀ s₁ e
  have f₀ := compose hu (hx.add contDiff_id) v sb s₀
  have w₀ := add hw (hu.comp (hx.add contDiff_id)) sw f₀
  have t := add (hw.add (hu.comp (hx.add contDiff_id)))
    ((hf.comp (hx.add contDiff_id)).sub (hf.comp (hy.add contDiff_id))) w₀ h
  exact resize t le_rfl (le_of_eq (by unfold joinCost price;ring))

lemma product_size {u v : E→E} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v)
    (hx : ContDiff ℝ ∞ x) (hy : ContDiff ℝ ∞ y)
    (sa : Size u (r+1) a) (sx : Size x (r+1) a) (sy : Size y (r+1) a)
    (sb : Size (v-u) r (d*b)) (se : Size (x-y) r (d*b)) (hb : 0≤b) :
    Size ((v+id) ∘ (x+id) - (u+id) ∘ (y+id)) r (d*joinCost r a b) := by
  have hm := le_add_of_nonneg_right (a:=a) hb
  have h := delta_size hu (hv.sub hu) (hx.sub hy) hx hy sa sb se
    (sx.mono le_rfl hm) (sy.mono le_rfl hm) se
  have e : (v+id) ∘ (x+id) - (u+id) ∘ (y+id) =
      delta u (v-u) (x-y) x y := by
    funext z
    simp only [delta,Pi.add_apply,Pi.sub_apply,Function.comp_apply,id_eq];abel
  rwa [e]

end HaefligerThurston.Fourier.Gauge

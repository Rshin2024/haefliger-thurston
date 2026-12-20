import FullSlotSplice
import FullSlotMaskSet

/-!
# Coherent splicing respects each cofinite mark and sheet test
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Paste
open ThinArray ThinArray.Slit Set Filter
open AffinePlot (Point last)

variable {I E G J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a : Weight I} {X : Medium a E} {n : ℕ} {x y u v : X.Plot n}

lemma projection [Group G] (φ : X.val →* G)
    (h : (X.observations.project φ).f x = (X.observations.project φ).f y)
    (k : (X.observations.project φ).f u = (X.observations.project φ).f v) (S : Set I) :
    (X.observations.project φ).f (plot S x u) = (X.observations.project φ).f (plot S y v) := by
  apply Medium.project_eq.mpr
  intro t
  change φ (product S x u t) = φ (product S y v t)
  rw [product,product,map_mul,map_mul,Medium.project_eq.mp h,Medium.project_eq.mp k]

lemma physical (U : Patch a E) (h : Physical U.area x y) (k : Physical U.area u v) (S : Set I) :
    Physical U.area (plot S x u) (plot S y v) :=
  (U.physical_pair _ _).mpr (projection _ ((U.physical_pair _ _).mp h)
    ((U.physical_pair _ _).mp k) S)

lemma outer (U : I → Set E) (h : Physical (exterior a U) x y)
    (k : Physical (exterior a U) u v) (S : Set I) :
    Physical (exterior a U) (plot S x u) (plot S y v) :=
  (exterior_iff U _ _).mpr (projection _ ((exterior_iff U _ _).mp h)
    ((exterior_iff U _ _).mp k) S)

lemma layers (T : Slit.Layers a E J)
    (h : (Fourier.Slot.Rect.compact T X).same x y)
    (k : (Fourier.Slot.Rect.compact T X).same u v) (S : Set I) :
    (Fourier.Slot.Rect.compact T X).same (plot S x u) (plot S y v) := by
  classical
  obtain ⟨s,e⟩ := h
  obtain ⟨t,f⟩ := k
  exact ⟨s ∪ t,physical (T.patch (s ∪ t))
    (Fourier.Slot.Rect.across (T.mono Finset.subset_union_left) e)
    (Fourier.Slot.Rect.across (T.mono Finset.subset_union_right) f) S⟩

end HaefligerThurston.FiniteSlot.Paste

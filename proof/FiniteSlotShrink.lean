import SlitCellSelectors
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Smooth cutoffs on Euclidean parameter and spatial neighborhoods

A simplex can be kept pointwise fixed while the whole parameter space
is mapped into any specified open neighborhood of that simplex.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Rapid Set Filter Metric AffinePlot
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K U : Set E} {n : ℕ}

theorem cutoff (hk : IsClosed K) (hu : IsOpen U) (hs : K ⊆ U) :
    ∃ f : E → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, f x ∈ Icc (0:ℝ) 1) ∧
      (∀ x ∈ K, f x = 1) ∧ ∀ x ∉ U, f x = 0 := by
  obtain ⟨f,hf,df,rf⟩ := hu.exists_contDiff_support_eq (n:=⊤)
  obtain ⟨g,hg,dg,rg⟩ := hk.isOpen_compl.exists_contDiff_support_eq (n:=⊤)
  have h₀ (x) : 0 ≤ f x := (rf (mem_range_self _)).1
  have h₁ (x) : 0 ≤ g x := (rg (mem_range_self _)).1
  have h₂ (x) : 0 < f x + g x := by
    by_cases e : x ∈ K
    · have he : f x ≠ 0 := show x ∈ Function.support f from hf.symm ▸ hs e
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (h₀ _) he.symm) (h₁ _)
    have he : g x ≠ 0 := show x ∈ Function.support g from hg.symm ▸ (show x ∈ Kᶜ from e)
    exact add_pos_of_nonneg_of_pos (h₀ _) (lt_of_le_of_ne (h₁ _) he.symm)
  refine ⟨fun x => f x / (f x + g x),df.div (df.add dg) (fun x => (h₂ x).ne'),?_,?_,?_⟩
  · exact fun x => ⟨div_nonneg (h₀ _) (h₂ _).le,(div_le_one (h₂ _)).mpr
      (le_add_of_nonneg_right (h₁ x))⟩
  · intro x hx
    have he : g x = 0 := Function.notMem_support.mp (by rw [hg];exact notMem_compl_iff.mpr hx)
    apply (div_eq_one_iff_eq (h₂ x).ne').mpr
    rw [he,add_zero]
  intro x hx
  have he : f x = 0 := Function.notMem_support.mp (by rwa [hf])
  dsimp only
  rw [he,zero_div]

theorem reduce_parameters (hk : IsCompact K) (hc : Convex ℝ K) (hx : K.Nonempty)
    (hu : IsOpen U) (hs : K ⊆ U) :
    ∃ f : E → E, ContDiff ℝ ∞ f ∧ (∀ x, f x ∈ U) ∧ ∀ x ∈ K, f x = x := by
  obtain ⟨r,hr,he⟩ := hk.exists_thickening_subset_open hu hs
  have h₀ : K ⊆ thickening r K := self_subset_thickening hr _
  obtain ⟨g,hg,h₁,h₂,h₃⟩ := cutoff hk.isClosed isOpen_thickening h₀
  obtain ⟨x,hx⟩ := hx
  refine ⟨fun y => g y • y + (1-g y) • x,hg.smul contDiff_id |>.add
    ((contDiff_const.sub hg).smul contDiff_const),?_,?_⟩
  · intro y
    by_cases hy : y ∈ thickening r K
    · exact he (hc.thickening r hy (h₀ hx) (h₁ y).1 (sub_nonneg.mpr (h₁ y).2) (by ring))
    dsimp only
    rw [h₃ y hy,zero_smul,sub_zero,one_smul,zero_add]
    exact hs hx
  intro y hy
  dsimp only
  rw [h₂ _ hy,one_smul,sub_self,zero_smul,add_zero]

theorem reduce_simplex {V : Set (Param n)} (h : IsOpen V) (e : domain n ⊆ V) :
    ∃ f : Param n → Param n, ContDiff ℝ ∞ f ∧ (∀ x, f x ∈ V) ∧ ∀ x ∈ domain n, f x = x :=
  reduce_parameters (compact n) (convex_stdSimplex ℝ (Fin (n+1))) ⟨_,(last n).property⟩ h e

end HaefligerThurston.FiniteSlot

import Family.Base

/-! Uniform support and order-(d+1) displacement estimates under group operations. -/
noncomputable section
namespace HTFamily

open FiniteOrderTools.Rapid
open scoped ContDiff

variable {d : ℕ}

theorem ctrl.regular [NeZero d] {f : D d} {C : ℝ} (hf : ctrl C f) :
    ContDiff ℝ (d + 1) (f : E d → E d) := by
  simpa using hf.1.regular

theorem ctrl.inv [NeZero d] {f : D d} {C : ℝ} (hf : ctrl C f) : ctrl C f⁻¹ := by
  refine ⟨hf.2, ?_⟩
  rw [inv_inv]
  exact hf.1

theorem ctrl.nonneg [NeZero d] {f : D d} {C : ℝ} (hf : ctrl C f) : 0 ≤ C :=
  hf.1.nonneg

theorem uniformD_one [NeZero d] : uniformD (1 : Maps d) := by
  have h : Critical.Small (d + 1) 1 1 (1 : D d) := by
    refine ⟨Critical.Shift.Supported.one _, contDiff_id, contDiff_id, ?_⟩
    change Size ((id : E d → E d) - id) (d + 1) 1
    rw [sub_self]
    intro x i _
    rw [iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
    exact zero_le_one
  exact ⟨1, le_rfl, fun _ => ⟨h, h⟩⟩

theorem uniformD.one [NeZero d] : uniformD (1 : Maps d) := uniformD_one

theorem uniformD.inv [NeZero d] {g : Maps d} (hg : uniformD g) : uniformD g⁻¹ := by
  obtain ⟨C, hC, h⟩ := hg
  exact ⟨C, hC, fun n => (h n).inv⟩

private def pairCost (d : ℕ) (C : ℝ) : ℝ :=
  C + (Nat.factorial (d + 1) : ℝ) * C * (C + 1)^(d + 1)

/-- The inner displacement need not be at most one. -/
private theorem composedSmall {C : ℝ} {f g : D d}
    (hf : Critical.Small (d + 1) C C f) (hg : Critical.Small (d + 1) C C g) :
    Critical.Small (d + 1) C (pairCost d C) (f * g) := by
  refine ⟨hf.supp.mul hg.supp, hf.regular.comp hg.regular, hg.back.comp hf.back, ?_⟩
  have hu : ContDiff ℝ (d + 1 : ℕ) ((f : E d → E d) - id) := hf.regular.sub contDiff_id
  have hv : ContDiff ℝ (d + 1 : ℕ) ((g : E d → E d) - id) := hg.regular.sub contDiff_id
  have hw := Critical.Calculus.size_comp hu hg.regular hf.size hg.size
  have he : ((f * g : D d) : E d → E d) - id =
      ((g : E d → E d) - id) + ((f : E d → E d) - id) ∘ (g : E d → E d) := by
    funext x
    simp only [Equiv.Perm.mul_apply, Pi.sub_apply, Pi.add_apply, Function.comp_apply, id_eq]
    abel
  rw [he]
  intro x i hi
  rw [iteratedFDeriv_add (Critical.Calculus.lower hv hi)
    (Critical.Calculus.lower (hu.comp hg.regular) hi), Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (hg.size x i hi) (hw x i hi))

theorem uniformD.mul [NeZero d] {g h : Maps d} (hg : uniformD g) (hh : uniformD h) :
    uniformD (g * h) := by
  obtain ⟨A, hA, ha⟩ := hg
  obtain ⟨B, _, hb⟩ := hh
  let C := max A B
  have left : A ≤ C := le_max_left _ _
  have right : B ≤ C := le_max_right _ _
  refine ⟨max C (pairCost d C), (hA.trans left).trans (le_max_left _ _), fun n => ?_⟩
  change ctrl (max C (pairCost d C)) (g n * h n)
  constructor
  · exact (composedSmall ((ha n).1.mono left left) ((hb n).1.mono right right)).mono
      (le_max_left _ _) (le_max_right _ _)
  · rw [mul_inv_rev]
    exact (composedSmall ((hb n).2.mono right right) ((ha n).2.mono left left)).mono
      (le_max_left _ _) (le_max_right _ _)

end HTFamily

import PlaceTrackArray

/-!
# Compact isotopies that never enlarge the first coordinate

For two prescribed widths r < s, the endpoint fixes the closed strip
of width r pointwise and moves a chosen bounded ball into the strip
of width s. One can therefore also repair an already given primitive
without disturbing its boundary.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid Shifts ThinArray AffinePlot Set Metric Real
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {r s L : ℝ}

lemma isotopy_step {u : E → E} (hu : ContDiff ℝ ∞ u) (hs : HasCompactSupport u) :
    ∃ (δ : ℝ) (g : Diff E), 0 < δ ∧ δ < 1 ∧ Isotopic g ∧ ∀ z, g • z = z + δ • u z := by
  obtain ⟨C,hC,h⟩ := compact_size hu hs 1
  let δ := (1/2:ℝ)/(C+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ < 1 := (div_lt_one (by positivity : 0 < C+1)).mpr (by linarith)
  obtain ⟨R,hR⟩ := hs.isCompact.isBounded.subset_closedBall (0:E)
  let c := fun t => smoothTransition t * δ
  have hc (t : ℝ) : 0 ≤ c t := mul_nonneg (smoothTransition.nonneg _) hδ.le
  have he (t : ℝ) (z : E) : ‖fderiv ℝ (c t • u) z‖ ≤ 1/2 := by
    rw [fderiv_const_smul (hu.differentiable (by simp) _),norm_smul,Real.norm_of_nonneg (hc t)]
    have h₁ : ‖fderiv ℝ u z‖ ≤ C := by simpa only [norm_iteratedFDeriv_one] using h z 1 le_rfl
    apply (mul_le_mul (mul_le_of_le_one_left hδ.le (smoothTransition.le_one t))
      (h₁.trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _) hδ.le).trans_eq
    exact div_mul_cancel₀ _ (by positivity : C+1 ≠ 0)
  have ho (t : ℝ) (z : E) (hz : R < ‖z‖) : c t • u z = 0 := by
    have he : u z = 0 := image_eq_zero_of_notMem_tsupport
      (fun h => hz.not_ge (mem_closedBall_zero_iff.mp (hR h)))
    rw [he,smul_zero]
  choose p hp hq using fun t => AffinePlot.single_shift (contDiff_const.smul hu) (ho t) (he t)
  have hf : ContDiff ℝ ∞ (applyFamily p) := by
    have e : applyFamily p = fun z : ℝ × E => z.2 + c z.1 • u z.2 := funext fun z => hq _ _
    rw [e]
    exact contDiff_snd.add (((smoothTransition.contDiff.comp contDiff_fst).mul
      contDiff_const).smul (hu.comp contDiff_snd))
  refine ⟨δ,p 1,hδ,hd,⟨p,R,?_,?_,hp,hf,?_⟩,?_⟩
  · intro t ht
    apply FaithfulSMul.eq_of_smul_eq_smul (α:=E)
    intro z
    simp [hq,smoothTransition.zero_of_nonpos ht]
  · intro t ht
    apply FaithfulSMul.eq_of_smul_eq_smul (α:=E)
    intro z
    simp only [hq,smoothTransition.one_of_one_le ht,smoothTransition.one]
  · rw [contDiff_iff_contDiffAt]
    exact fun q => inverse_smooth (q:=q) (F:=p) hf.contDiffAt
  · intro z
    simp [hq,smoothTransition.one]

structure Narrowing (r : ℝ) (g : Diff (ℝ × E)) : Prop where
  iso : Isotopic g
  fixed : ∀ z : ℝ × E, |z.1| ≤ r → g • z = z
  width : ∀ z : ℝ × E, |(g • z).1| ≤ |z.1|
  passive : ∀ z : ℝ × E, (g • z).2 = z.2

variable {g : Diff (ℝ × E)}

omit [FiniteDimensional ℝ E] in
lemma Narrowing.pow (h : Narrowing r g) (m : ℕ) : Narrowing r (g^m) := by
  obtain ⟨p,R,hp⟩ := h.iso
  refine ⟨⟨_,_,hp.pow m⟩,?_,?_,?_⟩
  · intro z hz
    induction m with
    | zero => rw [pow_zero,one_smul]
    | succ m ih => rw [pow_succ',mul_smul,ih,h.fixed z hz]
  · intro z
    induction m with
    | zero => rw [pow_zero,one_smul]
    | succ m ih => rw [pow_succ',mul_smul];exact (h.width _).trans ih
  · intro z
    induction m with
    | zero => rw [pow_zero,one_smul]
    | succ m ih => rw [pow_succ',mul_smul,h.passive,ih]

omit [FiniteDimensional ℝ E] in
lemma Narrowing.norm (h : Narrowing r g) (z : ℝ × E) : ‖g • z‖ ≤ ‖z‖ := by
  simp only [Prod.norm_def,Real.norm_eq_abs,h.passive]
  exact max_le_max (h.width z) le_rfl

end HaefligerThurston.Placement.Linear

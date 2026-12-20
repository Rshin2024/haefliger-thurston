import ThinArraySqueeze

/-!
# A single compact coordinate compression for an arbitrary finite list

The two radii controlling the filling and its boundary are independent.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Metric
open scoped ContDiff

variable {D Q P : Type} [NormedAddCommGroup D] [NormedAddCommGroup Q]
  [NormedAddCommGroup P] [NormedSpace ℝ D] [NormedSpace ℝ Q] [NormedSpace ℝ P]
  [FiniteDimensional ℝ D] [FiniteDimensional ℝ Q] [FiniteDimensional ℝ P]
  {r s L : ℝ}

lemma squeeze_step (D Q P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (hr : 0 < r) (hs : r < s) (hl : 0 < L) :
    ∃ (g : Diff (Space D Q P)) (ρ : ℝ), Squeeze r g ∧ 0 < ρ ∧ ρ < 1 ∧
      ∀ z : Space D Q P, ‖z‖ ≤ L → ‖(g • z).2.1‖ ≤ max s (ρ * ‖z.2.1‖) := by
  let φ : ContDiffBump (0:Space D Q P) := ⟨L,L+1,hl,by linarith⟩
  let ψ : ContDiffBump (0:Q) := ⟨r,s,hr,hs⟩
  let f := fun z : Space D Q P => φ z * (1-ψ z.2.1)
  let u := fun z : Space D Q P => f z • ((0:D),-z.2.1,(0:P))
  have hf : ContDiff ℝ ∞ f := φ.contDiff.mul (contDiff_const.sub
    (ψ.contDiff.comp (contDiff_fst.comp contDiff_snd)))
  have hu : ContDiff ℝ ∞ u := hf.smul
    (contDiff_const.prodMk ((contDiff_fst.comp contDiff_snd).neg.prodMk contDiff_const))
  have hk : HasCompactSupport u := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:Space D Q P) φ.rOut)
    intro z hz
    have he := φ.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr hz)).le
    simp only [u,f,he,zero_mul,zero_smul]
  obtain ⟨δ,g,h₀,h₁,hg⟩ := small_linear_step hu hk
  have hc (z : Space D Q P) :
      g • z = (z.1,(1-δ*f z) • z.2.1,z.2.2) := by
    rw [hg,sub_smul,one_smul,mul_smul]
    ext <;> simp [u,sub_eq_add_neg]
  have hpos (z : Space D Q P) : 0 ≤ 1-δ*f z := by
    have hf₁ : f z ≤ 1 := mul_le_one₀ φ.le_one (sub_nonneg.mpr ψ.le_one)
      (sub_le_self _ ψ.nonneg)
    exact sub_nonneg.mpr (mul_le_one₀ h₁.le (mul_nonneg φ.nonneg (sub_nonneg.mpr ψ.le_one)) hf₁)
  have hnorm (z : Space D Q P) :
      ‖(g • z).2.1‖ = (1-δ*f z) * ‖z.2.1‖ := by
    rw [hc,norm_smul,Real.norm_of_nonneg (hpos z)]
  have hle (z : Space D Q P) : ‖(g • z).2.1‖ ≤ ‖z.2.1‖ := by
    rw [hnorm]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (sub_le_self _ (mul_nonneg h₀.le (mul_nonneg φ.nonneg (sub_nonneg.mpr ψ.le_one))))
  have hg₀ : Squeeze r g := by
    refine ⟨fun z => by rw [hc],fun z => by rw [hc],hle,?_⟩
    intro z hz
    have he : ψ z.2.1 = 1 := ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz)
    simp [hc,f,he]
  refine ⟨g,1-δ,hg₀,by linarith,by linarith,?_⟩
  intro z hz
  rcases le_total ‖z.2.1‖ s with h|h
  · exact (hle z).trans (h.trans (le_max_left ..))
  · have e : ψ z.2.1 = 0 := ψ.zero_of_le_dist (by rw [dist_zero_right]; exact h)
    have p : φ z = 1 := φ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz)
    rw [hnorm]
    simp only [f,e,p,sub_zero,mul_one]
    exact le_max_right ..

theorem squeeze_into (D Q P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (hr : 0 < r) (hs : r < s) (hl : 0 < L) :
    ∃ g : Diff (Space D Q P), Squeeze r g ∧ ∀ z : Space D Q P, ‖z‖ ≤ L → ‖(g • z).2.1‖ ≤ s := by
  obtain ⟨g,ρ,hg,h₀,h₁,hc⟩ := squeeze_step D Q P hr hs hl
  have sp := hr.trans hs
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (div_pos sp hl) h₁
  refine ⟨g^n,hg.pow n,?_⟩
  intro z hz
  have hq : ‖z.2.1‖ ≤ L := (norm_fst_le z.2).trans ((norm_snd_le z).trans hz)
  exact (hg.iterate sp.le h₀.le h₁.le hc n hz).trans
    (max_le le_rfl ((mul_le_mul_of_nonneg_left hq (pow_nonneg h₀.le n)).trans
      ((lt_div_iff₀ hl).mp hn).le))

end HaefligerThurston.ThinArray

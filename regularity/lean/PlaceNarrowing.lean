import PlaceCompress

/-!
# Shrinking a bounded set in the first coordinate relative to a strip
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid Shifts ThinArray AffinePlot Set Metric Real
open scoped ContDiff

variable {r s L : ℝ}

theorem narrow (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hr : 0 < r) (hs : r < s) (hl : 0 < L) :
    ∃ g : Diff (ℝ × E), Narrowing r g ∧
      ∀ z : ℝ × E, ‖z‖ ≤ L → |(g • z).1| ≤ s := by
  let φ : ContDiffBump (0:ℝ × E) := ⟨L,L+1,hl,by linarith⟩
  let ψ : ContDiffBump (0:ℝ) := ⟨r,s,hr,hs⟩
  let f := fun z : ℝ × E => φ z * (1-ψ z.1)
  let u := fun z : ℝ × E => f z • (-z.1,(0:E))
  have hf : ContDiff ℝ ∞ f := φ.contDiff.mul (contDiff_const.sub (ψ.contDiff.comp contDiff_fst))
  have hu : ContDiff ℝ ∞ u := hf.smul (contDiff_fst.neg.prodMk contDiff_const)
  have hk : HasCompactSupport u := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:ℝ × E) φ.rOut)
    intro z hz
    have he := φ.zero_of_le_dist (not_le.mp (mt mem_closedBall.mpr hz)).le
    simp only [u,f,he,zero_mul,zero_smul]
  obtain ⟨δ,g,h₀,h₁,hi,hg⟩ := isotopy_step hu hk
  have hc (z : ℝ × E) : g • z = ((1-δ*f z) * z.1,z.2) := by
    rw [hg]
    ext <;> simp [u]
    ring
  have hpos (z : ℝ × E) : 0 ≤ 1-δ*f z := by
    have hf₁ : f z ≤ 1 := mul_le_one₀ φ.le_one (sub_nonneg.mpr ψ.le_one)
      (sub_le_self _ ψ.nonneg)
    exact sub_nonneg.mpr (mul_le_one₀ h₁.le (mul_nonneg φ.nonneg (sub_nonneg.mpr ψ.le_one)) hf₁)
  have hw (z : ℝ × E) : |(g • z).1| = (1-δ*f z) * |z.1| := by
    rw [hc,abs_mul,abs_of_nonneg (hpos z)]
  have hle (z : ℝ × E) : |(g • z).1| ≤ |z.1| := by
    rw [hw]
    exact mul_le_of_le_one_left (abs_nonneg _)
      (sub_le_self _ (mul_nonneg h₀.le (mul_nonneg φ.nonneg (sub_nonneg.mpr ψ.le_one))))
  have hn : Narrowing r g := by
    refine ⟨hi,?_,hle,fun z => by rw [hc]⟩
    intro z hz
    have he : ψ z.1 = 1 := ψ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr
      (by rwa [Real.norm_eq_abs]))
    simp [hc,f,he]
  let ρ := 1-δ
  have hp : 0 < ρ := sub_pos.mpr h₁
  have hρ : ρ < 1 := sub_lt_self _ h₀
  have step (z : ℝ × E) (hz : ‖z‖ ≤ L) : |(g • z).1| ≤ max s (ρ*|z.1|) := by
    rcases le_total |z.1| s with h|h
    · exact (hle z).trans (h.trans (le_max_left ..))
    have e : ψ z.1 = 0 := ψ.zero_of_le_dist (by rw [dist_zero_right,Real.norm_eq_abs]; exact h)
    have p : φ z = 1 := φ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz)
    rw [hw]
    simp only [f,e,p,sub_zero,mul_one]
    exact le_max_right ..
  have hs' := hr.trans hs
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (div_pos hs' hl) hρ
  refine ⟨g^m,hn.pow m,?_⟩
  intro z hz
  have e (j : ℕ) : |(g^j • z).1| ≤ max s (ρ^j * |z.1|) := by
    induction j with
    | zero => rw [pow_zero,pow_zero,one_smul,one_mul]; exact le_max_right ..
    | succ j ih =>
      rw [pow_succ',mul_smul,pow_succ',mul_assoc]
      apply (step _ (((hn.pow j).norm z).trans hz)).trans
      apply max_le (le_max_left ..)
      apply (mul_le_mul_of_nonneg_left ih hp.le).trans
      rw [mul_max_of_nonneg _ _ hp.le]
      exact max_le ((mul_le_of_le_one_left hs'.le hρ.le).trans (le_max_left ..)) (le_max_right ..)
  have hx : |z.1| ≤ L := by rw [← Real.norm_eq_abs];exact (norm_fst_le z).trans hz
  exact (e m).trans (max_le le_rfl ((mul_le_mul_of_nonneg_left hx (pow_nonneg hp.le m)).trans
    ((lt_div_iff₀ hl).mp hm).le))

end HaefligerThurston.Placement.Linear

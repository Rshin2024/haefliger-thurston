import CompactGroup
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The cutoff rational shift with smooth parameter dependence

The same small constant works for all smooth choices of a passive parameter
with values in [0,1]. Smoothness of the inverse is joint in all variables.
-/

noncomputable section
namespace HaefligerThurston.Shifts
open Filter Topology Set Metric
open scoped ContDiff

def f : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
def χ : ContDiffBump (0 : ℝ) := ⟨2, 3, by norm_num, by norm_num⟩

lemma f_one {x : ℝ} (hx : |x| ≤ 1) : f x = 1 :=
  f.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hx)

lemma f_zero {x : ℝ} (hx : 2 ≤ |x|) : f x = 0 :=
  f.zero_of_le_dist (by rw [dist_zero_right, Real.norm_eq_abs]; exact hx)

lemma χ_one {x : ℝ} (hx : |x| ≤ 2) : χ x = 1 :=
  χ.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact hx)

lemma χ_zero {x : ℝ} (hx : 3 ≤ |x|) : χ x = 0 :=
  χ.zero_of_le_dist (by rw [dist_zero_right, Real.norm_eq_abs]; exact hx)

lemma χ_range (x : ℝ) : χ x ∈ Icc (0:ℝ) 1 := ⟨χ.nonneg,χ.le_one⟩

private lemma small :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ ∀ c ∈ Icc (0:ℝ) 1, ∀ x : ℝ,
      1/2 ≤ 1 + e*c*x*f x ∧ 1/2 ≤ 1 - e*c*x^2*deriv f x := by
  have hf : ContDiff ℝ ∞ f := f.contDiff
  have h₁ : HasCompactSupport (fun x : ℝ => x * f x) :=
    HasCompactSupport.mul_left (f := id) f.hasCompactSupport
  have h₂ : HasCompactSupport (fun x : ℝ => x^2 * deriv f x) :=
    HasCompactSupport.mul_left (f := fun x : ℝ => x^2) f.hasCompactSupport.deriv
  obtain ⟨A,hA⟩ := h₁.exists_bound_of_continuous (continuous_id.mul hf.continuous)
  obtain ⟨B,hB⟩ := h₂.exists_bound_of_continuous
    ((continuous_id.pow 2).mul (hf.continuous_deriv (by simp)))
  have ha := (norm_nonneg _).trans (hA 0)
  have hb := (norm_nonneg _).trans (hB 0)
  let e := 1 / (2 * (A + B + 1))
  have he : 0 < e := by unfold e; positivity
  have hE : e * (A+B+1) = 1/2 := by unfold e; field_simp
  refine ⟨e,he,by nlinarith,?_⟩
  intro c hc x
  have h (z : ℝ) (hz : |z| ≤ A+B+1) : |e*c*z| ≤ 1/2 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg he.le hc.1)]
    rw [← hE]
    exact mul_le_mul (mul_le_of_le_one_right he.le hc.2) hz (abs_nonneg _) he.le
  have hx := h (x * f x) (by rw [← Real.norm_eq_abs]; exact (hA x).trans (by linarith))
  have hy := h (x^2 * deriv f x) (by rw [← Real.norm_eq_abs]; exact (hB x).trans (by linarith))
  rw [← mul_assoc] at hx hy
  constructor <;> linarith [(abs_le.mp hx).1, (abs_le.mp hy).2]

def ε : ℝ := small.choose
lemma ε_pos : 0 < ε := small.choose_spec.1
lemma ε_le_one : ε ≤ 1 := small.choose_spec.2.1
lemma denominator {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (x : ℝ) :
    1/2 ≤ 1 + ε*c*x*f x := (small.choose_spec.2.2 c hc x).1
lemma numerator {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (x : ℝ) :
    1/2 ≤ 1 - ε*c*x^2*deriv f x := (small.choose_spec.2.2 c hc x).2

def ψ (c x : ℝ) := x / (1 + ε*c*x*f x)

lemma ψ_out (c : ℝ) {x : ℝ} (hx : 2 ≤ |x|) : ψ c x = x := by
  simp [ψ,f_zero hx]

lemma ψ_zero (x : ℝ) : ψ 0 x = x := by simp [ψ]

lemma hasDerivAt_ψ {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (x : ℝ) :
    HasDerivAt (ψ c) ((1 - ε*c*x^2*deriv f x) / (1 + ε*c*x*f x)^2) x := by
  have hf : ContDiff ℝ ∞ f := f.contDiff
  have h := ((hasDerivAt_id x).const_mul (ε*c)).mul
    ((hf.differentiable (by simp)) x).hasDerivAt
  have hn : 1 + ε*c*x*f x ≠ 0 := by linarith [denominator hc x]
  convert! (hasDerivAt_id x).div (h.const_add 1) hn using 1
  simp only [id_eq, Pi.mul_apply]
  ring

lemma deriv_ψ_pos {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (x : ℝ) : 0 < deriv (ψ c) x := by
  rw [(hasDerivAt_ψ hc x).deriv]
  have h : 0 < 1 + ε*c*x*f x := by linarith [denominator hc x]
  exact div_pos (by linarith [numerator hc x]) (by positivity)

lemma ψ_strictMono {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) : StrictMono (ψ c) :=
  strictMono_of_deriv_pos (deriv_ψ_pos hc)

lemma χ_ψ {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (x : ℝ) : χ (ψ c x) = χ x := by
  by_cases hx : 2 ≤ |x|
  · rw [ψ_out c hx]
  rw [χ_one (le_of_not_ge hx)]
  apply χ_one
  obtain ⟨h₁,h₂⟩ := abs_le.mp (le_of_not_ge hx)
  have ha := (ψ_strictMono hc).monotone h₁
  have hb := (ψ_strictMono hc).monotone h₂
  rw [ψ_out c (by norm_num : 2 ≤ |(-2:ℝ)|)] at ha
  rw [ψ_out c (by norm_num : 2 ≤ |(2:ℝ)|)] at hb
  exact abs_le.mpr ⟨ha,hb⟩

lemma ψ_bijective {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) : Function.Bijective (ψ c) := by
  refine ⟨(ψ_strictMono hc).injective,?_⟩
  intro y
  by_cases hy : 2 ≤ |y|
  · exact ⟨y, ψ_out c hy⟩
  have h : Continuous (ψ c) := continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_ψ hc x).continuousAt
  have hmem : y ∈ Icc (ψ c (-2)) (ψ c 2) := by
    rw [ψ_out c (by norm_num : 2 ≤ |(-2:ℝ)|), ψ_out c (by norm_num : 2 ≤ |(2:ℝ)|)]
    exact abs_le.mp (le_of_not_ge hy)
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (by norm_num : (-2:ℝ) ≤ 2) h.continuousOn hmem
  exact ⟨x,hx⟩


section Parameter
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {c : E → ℝ}

/-- Vary the coefficient smoothly with any finite-dimensional passive parameter. -/
def skew (c : E → ℝ) (p : ℝ × E) := (ψ (c p.2) p.1, p.2)

lemma skew_smooth (h : ContDiff ℝ ∞ c) (hc : ∀ y, c y ∈ Icc (0:ℝ) 1) :
    ContDiff ℝ ∞ (skew c) := by
  have hf : ContDiff ℝ ∞ f := f.contDiff
  have hd : ContDiff ℝ ∞ (fun p : ℝ × E => 1 + ε*c p.2*p.1*f p.1) :=
    contDiff_const.add (((contDiff_const.mul (h.comp contDiff_snd)).mul
      contDiff_fst).mul (hf.comp contDiff_fst))
  exact (contDiff_fst.div hd (fun p => by
    linarith [denominator (hc p.2) p.1])).prodMk contDiff_snd

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
lemma skew_bijective (hc : ∀ y, c y ∈ Icc (0:ℝ) 1) : Function.Bijective (skew c) := by
  constructor
  · rintro ⟨x,y⟩ ⟨u,v⟩ h
    have hy : y = v := congrArg Prod.snd h
    subst v
    have hx : x = u := (ψ_bijective (hc y)).1 (congrArg Prod.fst h)
    exact Prod.ext hx rfl
  · rintro ⟨u,v⟩
    obtain ⟨x,hx⟩ := (ψ_bijective (hc v)).2 u
    exact ⟨(x,v),Prod.ext hx rfl⟩

lemma skew_deriv_injective (h : ContDiff ℝ ∞ c) (hc : ∀ y, c y ∈ Icc (0:ℝ) 1)
    (p : ℝ × E) : Function.Injective (fderiv ℝ (skew c) p) := by
  let A := fderiv ℝ (skew c) p
  have hA : HasFDerivAt (skew c) A p :=
    ((skew_smooth h hc).differentiable (by simp) p).hasFDerivAt
  have h₁ : (A (1,0)).1 = deriv (ψ (c p.2)) p.1 := by
    have ht := (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hg := hA.fst.comp_hasDerivAt p.1 ht
    exact hg.deriv.symm
  have h₂ : ∀ q, (A q).2 = q.2 := by
    intro q
    exact DFunLike.congr_fun (hA.snd.unique hasFDerivAt_snd) q
  refine (injective_iff_map_eq_zero A).mpr ?_
  rintro ⟨u,v⟩ hv
  have hv' : v = 0 := (h₂ (u,v)).symm.trans (congrArg Prod.snd hv)
  subst v
  have hu : A (u,0) = u • A (1,0) := by
    rw [← map_smul]
    simp
  rw [hu] at hv
  have hz : u * (A (1,0)).1 = 0 := congrArg Prod.fst hv
  have hn : (A (1,0)).1 ≠ 0 := by rw [h₁]; exact (deriv_ψ_pos (hc p.2) p.1).ne'
  exact Prod.ext ((mul_eq_zero.mp hz).resolve_right hn) rfl

def skewEquiv (c : E → ℝ) (hc : ∀ y, c y ∈ Icc (0:ℝ) 1) : Equiv.Perm (ℝ × E) :=
  Equiv.ofBijective (skew c) (skew_bijective hc)

theorem skew_inverse_smooth [FiniteDimensional ℝ E] (h : ContDiff ℝ ∞ c)
    (hc : ∀ y, c y ∈ Icc (0:ℝ) 1) : ContDiff ℝ ∞ (skewEquiv c hc).symm := by
  let e := skewEquiv c hc
  rw [contDiff_iff_contDiffAt]
  intro q
  obtain ⟨p,rfl⟩ := e.surjective q
  let A := (fderiv ℝ (skew c) p).toLinearMap
  have hinj : Function.Injective A := skew_deriv_injective h hc p
  have hbij : Function.Bijective A := ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩
  let L := (LinearEquiv.ofBijective A hbij).toContinuousLinearEquiv
  have hL : HasFDerivAt (⇑e) (L : (ℝ × E) →L[ℝ] (ℝ × E)) p :=
    ((skew_smooth h hc).differentiable (by simp) p).hasFDerivAt
  have hs : ContDiffAt ℝ ∞ (⇑e) p := (skew_smooth h hc).contDiffAt
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  apply (hs.to_localInverse hL hn).congr_of_eventuallyEq
  exact (hs.hasStrictFDerivAt' hL hn).localInverse_unique
    (g := ⇑e.symm) (Eventually.of_forall e.symm_apply_apply)

end Parameter
end HaefligerThurston.Shifts

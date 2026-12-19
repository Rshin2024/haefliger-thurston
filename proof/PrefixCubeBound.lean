import PrefixCubeLinear
/-!
# Bounds from the nominal cube of frequencies

All the low spatial losses are explicit polynomials in the nominal
radius. At high order r the derivative contribution has slope one.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Torus
open MeasureTheory Smooth Phase Finset
open scoped NNReal Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L δ : ℝ} {F G : Field ι}

def number (ι : Type) [Fintype ι] (L : ℝ) := Fintype.card ι * (3*L)^Fintype.card ι
def slope (ι : Type) [Fintype ι] (L : ℝ) := 2*Real.pi * (Fintype.card ι*L)
def loss (ι : Type) [Fintype ι] (L : ℝ) := 1 + number ι L * (1+slope ι L)

lemma basic (ι : Type) [Fintype ι] (hl : 0 ≤ L) :
    1 ≤ loss ι L ∧ number ι L ≤ loss ι L ∧ number ι L * slope ι L ≤ loss ι L := by
  have h : 0 ≤ number ι L := by unfold number;positivity
  have g : 0 ≤ slope ι L := by unfold slope;positivity
  unfold loss
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  rw [mul_add,mul_one]
  exact ⟨by linarith [mul_nonneg h g],by linarith⟩

lemma freq_le {k : ι → ℤ} (h : ‖k‖ ≤ L) : ‖freq k‖ ≤ Fintype.card ι * L := by
  apply Evaluation.vector_norm;intro i
  change ‖(k i:ℝ)‖ ≤ L
  rw [Int.norm_cast_real]
  exact (norm_le_pi_norm k i).trans h

namespace Cube

lemma col_bound (h : Cube L F) (hl : 1 ≤ L) (hδ : 0 ≤ δ)
    (hb : ∀ i k, ‖modes F i k‖ ≤ δ) (i : ι) (x : Space ι) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (col F i) x‖ ≤ (3*L)^Fintype.card ι * (δ*(slope ι L)^r) := by
  have h0 := zero_le_one.trans hl
  let u := fun (k : ι → ℤ) y => modes F i k * char (freq k) y
  have he (k : ι → ℤ) : ContDiff ℝ ∞ (u k) := contDiff_const.mul (char_smooth _)
  have e (k) (hk : k ∈ box ι L) :
      ‖iteratedFDeriv ℝ r (u k) x‖ ≤ δ*(slope ι L)^r := by
    apply (term_bound (freq k) x r (modes F i k)).trans
    apply mul_le_mul (hb i k) _ (by positivity) hδ
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
      (freq_le ((box_iff h0).mp hk)) (by positivity)) r
  rw [h.expansion h0]
  change ‖iteratedFDeriv ℝ r (fun y => ∑ k ∈ box ι L, u k y) x‖ ≤ _
  rw [iteratedFDeriv_fun_sum_apply (f:=u)
    (fun k _ => ((he k).of_le (by simp)).contDiffAt)]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ _ e).trans
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right (count_box ι hl)
  unfold slope;positivity

lemma high (h : Cube L F) (hl : 1 ≤ L) (hδ : 0 ≤ δ)
    (hb : ∀ i k, ‖modes F i k‖ ≤ δ) (x : Space ι) (r : ℕ) :
    ‖iteratedFDeriv ℝ r F x‖ ≤ number ι L * (δ*(slope ι L)^r) := by
  have hv : 0 ≤ number ι L := by unfold number;positivity
  have hs : 0 ≤ slope ι L := by unfold slope;positivity
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro u
  rw [number,mul_assoc (Fintype.card ι:ℝ),mul_assoc (Fintype.card ι:ℝ)]
  apply Evaluation.vector_norm;intro i
  have he := (cproj i).iteratedFDeriv_comp_left h.smooth.contDiffAt
    (show (r:WithTop ℕ∞) ≤ ∞ by simp) (x:=x)
  have hh := (iteratedFDeriv ℝ r (cproj i ∘ F) x).le_opNorm u
  rw [he] at hh
  rw [←cproj_norm i]
  apply hh.trans
  rw [←he]
  exact mul_le_mul_of_nonneg_right (h.col_bound hl hδ hb i x r)
    (Finset.prod_nonneg fun _ _ => norm_nonneg _)

lemma low (h : Cube L F) (hl : 1 ≤ L) (hδ : 0 ≤ δ)
    (hb : ∀ i k, ‖modes F i k‖ ≤ δ) : Small (loss ι L * δ) F := by
  intro x
  have e := h.high hl hδ hb x 0
  rw [norm_iteratedFDeriv_zero,pow_zero,mul_one] at e
  exact e.trans (mul_le_mul_of_nonneg_right (basic ι (zero_le_one.trans hl)).2.1 hδ)

lemma lip (h : Cube L F) (hl : 1 ≤ L) (hb : Small δ F) : Lip (loss ι L*δ) F := by
  have hδ := hb.nn
  have hk := basic ι (zero_le_one.trans hl)
  let c : ℝ≥0 := ⟨loss ι L*δ,mul_nonneg (zero_le_one.trans hk.1) hδ⟩
  have he : LipschitzWith c F := by
    apply lipschitzWith_of_nnnorm_fderiv_le (h.smooth.differentiable (by simp))
    intro x
    change ‖fderiv ℝ F x‖ ≤ loss ι L*δ
    have e := h.high hl hδ (modes_bound hb) x 1
    rw [norm_iteratedFDeriv_one,pow_one,mul_comm δ,←mul_assoc] at e
    exact e.trans (mul_le_mul_of_nonneg_right hk.2.2 hδ)
  exact he.norm_sub_le

end Cube

lemma select_low (hl : 1 ≤ L) (h : Small δ F) :
    Small (loss ι L*δ) (select L F) :=
  (select_cube (zero_le_one.trans hl) F).low hl h.nn (select_mon L h)

lemma select_near (hl : 1 ≤ L) (hf : Continuous F) (hg : Continuous G) (h : Near δ F G) :
    Near (loss ι L*δ) (select L F) (select L G) := by
  have e := select_low hl h.small
  rw [select_sub (zero_le_one.trans hl) hf hg] at e
  exact e

end HaefligerThurston.Prefix.Torus

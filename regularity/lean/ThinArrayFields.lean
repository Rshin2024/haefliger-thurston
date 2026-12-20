import ThinArrayWeight
import Mathlib.Data.Nat.Choose.Sum

/-!
# Joint rapid estimates without any spatial support hypothesis

The same argument applies to a family of noncompact background
diffeomorphisms and to a compactly cut off displacement. All derivative
bounds in this file are global in the spatial variable.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter Real
open scoped ContDiff

variable {I E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a : Weight I} {w v : Witness a}
  {u f : I → E → F} {g : I → E → E} {c : I → E → ℝ}

structure Field (w : Witness a) (u : I → E → F) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (u i)
  norm : ∀ n, ∃ b : I → ℝ, Assembly.Rates.Rapid w.val b ∧ ∀ i, Size (u i) n (b i)

structure CostField (w : Witness a) (u : I → E → F) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (u i)
  norm : ∀ n, ∃ b : I → ℝ, Moderate w.val b ∧ ∀ i, Size (u i) n (b i)

lemma Field.relax (h : Field w u) (e : v.val ≤ w.val) : Field v u := by
  refine ⟨h.smooth,?_⟩
  intro n
  obtain ⟨b,hb,hk⟩ := h.norm n
  exact ⟨b,hb.relax (Eventually.of_forall e),hk⟩

lemma Field.add (h : Field w u) (k : Field w f) : Field w (fun i => u i + f i) := by
  refine ⟨fun _ => (h.smooth _).add (k.smooth _),?_⟩
  intro n
  obtain ⟨b,hb,hk⟩ := h.norm n
  obtain ⟨d,hd,hl⟩ := k.norm n
  exact ⟨_,rate_add hb hd,fun i x => At.add (h.smooth _) (k.smooth _) (hk i x) (hl i x)⟩

lemma action_estimate {n : ℕ} {b : ℝ} {x : E} {v : E → E}
    (hf : ContDiff ℝ ∞ v) (h : At v n x b) (k) (hk : 1 ≤ k) (hn : k ≤ n) :
    ‖iteratedFDeriv ℝ k (v + id) x‖ ≤ (b+1)^k := by
  rw [iteratedFDeriv_add (hf.of_le (by simp)) contDiff_id,Pi.add_apply]
  exact (norm_add_le _ _).trans ((add_le_add (h k hn) (id_bound k hk _)).trans
    (le_self_pow₀ (le_add_of_nonneg_left h.nonneg) (by omega : k ≠ 0)))

lemma Field.compose (h : Field w u) (k : Field w g) :
    Field w (fun i => u i ∘ (g i + id)) := by
  refine ⟨fun i => (h.smooth i).comp ((k.smooth i).add contDiff_id),?_⟩
  intro n
  obtain ⟨b,hb,hk⟩ := h.norm n
  obtain ⟨d,hd,hl⟩ := k.norm n
  obtain ⟨C,hC,hc⟩ := rate_bounded w.nonneg hd
  refine ⟨_,rate_scale (show 0 ≤ (n.factorial:ℝ)*(C+1)^n by positivity) hb,?_⟩
  intro i x j hj
  apply (norm_iteratedFDeriv_comp_le (n:=j) (h.smooth i) ((k.smooth i).add contDiff_id)
    (by simp) x ((hk i _).mono hj le_rfl)
    (fun l hp hle => action_estimate (k.smooth _) (hl i x) l hp (hle.trans hj))).trans
  have he := (hk i 0).nonneg
  have hd₀ := (hl i 0).nonneg
  have hn : (j.factorial:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hj
  rw [mul_right_comm _ _ (b i)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hn he)
    ((pow_le_pow_left₀ (by positivity) (add_le_add_left (hc i) _) _).trans
      (pow_le_pow_right₀ (by linarith) hj)) (by positivity) (by positivity)

lemma Field.smul (h : Field w u) (hc : CostField w c) :
    Field w (fun i x => c i x • u i x) := by
  refine ⟨fun i => (hc.smooth i).smul (h.smooth i),?_⟩
  intro n
  obtain ⟨b,hb,hk⟩ := h.norm n
  obtain ⟨d,hd,hl⟩ := hc.norm n
  refine ⟨_,rate_scale (show 0 ≤ (2:ℝ)^n by positivity)
    (hd.cost hb (fun i => (hk i 0).nonneg)),?_⟩
  intro i x j hj
  apply (norm_iteratedFDeriv_smul_le (hc.smooth i) (h.smooth i) x (n:=j) (by simp)).trans
  have he := (hk i 0).nonneg
  have hd₀ := (hl i 0).nonneg
  calc
    _ ≤ ∑ l ∈ Finset.range (j+1), (j.choose l:ℝ)*d i*b i := by
      apply Finset.sum_le_sum
      intro l hl'
      have hl'' := Finset.mem_range.mp hl'
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hl i x _ (by omega)) (by positivity))
        (hk i x _ (by omega)) (norm_nonneg _) (by positivity)
    _ = (2:ℝ)^j * (d i*b i) := by
      have eq : (∑ l ∈ Finset.range (j+1), (j.choose l:ℝ)) = 2^j := by
        exact_mod_cast Nat.sum_range_choose j
      rw [← Finset.sum_mul,← Finset.sum_mul,eq,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj)
      (mul_nonneg hd₀ he)

lemma Field.small (h : Field w u) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in cofinite, Size (u i) n ε := by
  obtain ⟨b,hb,hk⟩ := h.norm n
  filter_upwards [rate_little w.diverge hb he] with i hi
  exact fun x => (hk i x).mono le_rfl hi

lemma Field.displacement (h : Field w u) :
    ∀ᶠ i in cofinite, ∀ x, ‖u i x‖ ≤ exp (-w.val i) := by
  obtain ⟨b,hb,hk⟩ := h.norm 0
  have he : Assembly.Rates.Rapid w.val (fun i => exp (w.val i) * b i) :=
    hb.cost (K:=1) (d:=1) zero_le_one zero_le_one (fun _ => by simp)
  filter_upwards [rate_little w.diverge he zero_lt_one] with i hi
  intro x
  apply (hk i x).value.trans
  rw [exp_neg,← one_div]
  exact (le_div_iff₀' (exp_pos _)).mpr hi

end HaefligerThurston.ThinArray

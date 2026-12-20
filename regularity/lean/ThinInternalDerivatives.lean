import ThinInternalTransport

/-!
# Positive-order estimates on changing regions

Values themselves are excluded from this condition. In particular
composition allows a long translation or a rapidly rescaled time
parameter without imposing an absolute bound on its image.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Filter Real Set Metric
open scoped ContDiff

variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {A B c d : I → ℝ} {U W : I → Set E} {V : I → Set F}
  {u v : I → E → F} {g : I → E → G} {f : I → F → G}

lemma moderate_add (h : Moderate A c) (k : Moderate A d) (ha : ∀ i, 0 ≤ A i) :
    Moderate A (c+d) := by
  have e : Assembly.Rates.Cost A c := h.2
  exact ⟨fun i => add_nonneg (h.1 i) (k.1 i),e.add k.2 ha⟩

structure Jets (A : I → ℝ) (U : I → Set E) (u : I → E → F) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (u i)
  bound : ∀ n, ∃ c : I → ℝ, Moderate A c ∧
    ∀ i, ∀ x ∈ U i, ∀ k ≤ n, ‖iteratedFDeriv ℝ (k+1) (u i) x‖ ≤ c i

namespace Jets

lemma derivative (h : Jets A U u) (n : ℕ) :
    ∃ c : I → ℝ, Moderate A c ∧ ∀ i, ∀ x ∈ U i, At (fderiv ℝ (u i)) n x (c i) := by
  obtain ⟨c,hc,he⟩ := h.bound n
  refine ⟨c,hc,?_⟩
  intro i x hx k hk
  rw [norm_iteratedFDeriv_fderiv]
  exact he _ _ hx k hk

lemma raise (h : Jets A U u) (hb : ∀ i, 0 ≤ B i) (he : ∀ᶠ i in cofinite, A i ≤ B i) :
    Jets B U u := by
  refine ⟨h.smooth,?_⟩
  intro n
  obtain ⟨c,hc,he'⟩ := h.bound n
  exact ⟨_,moderate_raise hc hb he,he'⟩

lemma restrict (h : Jets A U u) (e : ∀ i, W i ⊆ U i) : Jets A W u := by
  refine ⟨h.smooth,?_⟩
  intro n
  obtain ⟨c,hc,he⟩ := h.bound n
  exact ⟨_,hc,fun i x hx => he i x (e i hx)⟩

lemma identity (A : I → ℝ) (U : I → Set E) : Jets A U (fun _ => id) :=
  ⟨fun _ => contDiff_id,fun _ => ⟨_,Moderate.one _,fun _ x _ k _ => id_bound _ (by omega) x⟩⟩

lemma constant (A : I → ℝ) (U : I → Set E) (v : I → F) : Jets A U (fun i _ => v i) := by
  refine ⟨fun _ => contDiff_const,fun _ => ⟨_,Moderate.const A (le_refl (0:ℝ)),?_⟩⟩
  intro i x _ k _
  simp [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]

lemma post (h : Jets A U u) (L : I → F →L[ℝ] G) (hl : Moderate A (fun i => ‖L i‖)) :
    Jets A U (fun i => L i ∘ u i) := by
  refine ⟨fun i => (L i).contDiff.comp (h.smooth i),?_⟩
  intro n
  obtain ⟨c,hc,he⟩ := h.bound n
  refine ⟨_,hl.mul hc,?_⟩
  intro i x hx k hk
  exact ((L i).norm_iteratedFDeriv_comp_left (h.smooth i).contDiffAt (by simp)).trans
    (mul_le_mul_of_nonneg_left (he i _ hx k hk) (norm_nonneg _))

lemma linear (A : I → ℝ) (U : I → Set E) (L : E →L[ℝ] F) :
    Jets A U (fun _ => ⇑L) :=
  (identity A U).post (fun _ => L) (Moderate.const _ (norm_nonneg L))

lemma add (h : Jets A U u) (k : Jets A U v) (ha : ∀ i, 0 ≤ A i) :
    Jets A U (fun i => u i + v i) := by
  refine ⟨fun i => (h.smooth i).add (k.smooth i),?_⟩
  intro n
  obtain ⟨c,hc,he⟩ := h.bound n
  obtain ⟨d,hd,hf⟩ := k.bound n
  refine ⟨_,moderate_add hc hd ha,?_⟩
  intro i x hx j hj
  rw [iteratedFDeriv_add ((h.smooth i).of_le (by simp)) ((k.smooth i).of_le (by simp)),Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (he i x hx j hj) (hf i x hx j hj))

lemma pair (h : Jets A U u) (k : Jets A U g) (ha : ∀ i, 0 ≤ A i) :
    Jets A U (fun i x => (u i x,g i x)) := by
  refine ⟨fun i => (h.smooth i).prodMk (k.smooth i),?_⟩
  intro n
  obtain ⟨c,hc,he⟩ := h.bound n
  obtain ⟨d,hd,hf⟩ := k.bound n
  have hb := moderate_add hc hd ha
  refine ⟨_,hb,?_⟩
  intro i x hx j hj
  rw [iteratedFDeriv_prodMk (h.smooth i).contDiffAt (k.smooth i).contDiffAt (by simp)]
  apply ContinuousMultilinearMap.opNorm_le_bound (hb.1 i)
  intro z
  rw [Prod.norm_def]
  exact max_le
    (((iteratedFDeriv ℝ (j+1) (u i) x).le_opNorm z).trans (mul_le_mul_of_nonneg_right
      ((he i x hx j hj).trans (le_add_of_nonneg_right (hd.1 i))) (by positivity)))
    (((iteratedFDeriv ℝ (j+1) (g i) x).le_opNorm z).trans (mul_le_mul_of_nonneg_right
      ((hf i x hx j hj).trans (le_add_of_nonneg_left (hc.1 i))) (by positivity)))

lemma scale (h : Jets A U u) {r : I → ℝ} (hr : Moderate A (fun i => |r i|)) :
    Jets A U (fun i x => r i • u i x) := by
  refine ⟨fun i => contDiff_const.smul (h.smooth i),?_⟩
  intro n
  obtain ⟨c,hc,he⟩ := h.bound n
  refine ⟨_,hr.mul hc,?_⟩
  intro i x hx j hj
  rw [iteratedFDeriv_const_smul_apply' ((h.smooth i).of_le (by simp)).contDiffAt,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (he i x hx j hj) (abs_nonneg _)

lemma sub_const {v : E → F} (h : ContDiff ℝ ∞ v) (x : E) (y : F) (k : ℕ) :
    iteratedFDeriv ℝ (k+1) (fun t => v t - y) x = iteratedFDeriv ℝ (k+1) v x := by
  change iteratedFDeriv ℝ (k+1) (v - fun _ => y) x = _
  rw [iteratedFDeriv_sub_apply (h.of_le (by simp)).contDiffAt contDiffAt_const,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k),Pi.zero_apply,sub_zero]

lemma comp (h : Jets A V f) (k : Jets A U u) (ha : ∀ i, 0 ≤ A i)
    (hv : ∀ i, MapsTo (u i) (U i) (V i)) : Jets A U (fun i => f i ∘ u i) := by
  refine ⟨fun i => (h.smooth i).comp (k.smooth i),?_⟩
  intro n
  obtain ⟨c,hc,he⟩ := h.bound n
  obtain ⟨d,hd,hf⟩ := k.bound n
  refine ⟨_,((Moderate.const _ (Nat.cast_nonneg (α:=ℝ) (n+1).factorial)).mul hc).mul
    ((hd.add_one ha).pow (n+1)),?_⟩
  intro i x hx j hj
  let q : F → G := fun z => f i z - f i (u i x)
  have hq : ContDiff ℝ ∞ q := (h.smooth i).sub contDiff_const
  have h₀ : At q (j+1) (u i x) (c i) := by
    intro l hl
    cases l with
    | zero =>
      rw [norm_iteratedFDeriv_zero,show q (u i x) = 0 from sub_self _,norm_zero]
      exact hc.1 _
    | succ l =>
      unfold q
      rw [sub_const (h.smooth i)]
      exact he i _ (hv i hx) l (by omega)
  have h₁ (l : ℕ) (hl : 1 ≤ l) (hl' : l ≤ j+1) :
      ‖iteratedFDeriv ℝ l (u i) x‖ ≤ (d i+1)^l := by
    apply le_trans _ (le_self_pow₀ (le_add_of_nonneg_left (hd.1 i)) (by omega : l ≠ 0))
    cases l with
    | zero => omega
    | succ l => exact (hf i _ hx l (by omega)).trans (le_add_of_nonneg_right zero_le_one)
  have hh := norm_iteratedFDeriv_comp_le (n:=j+1) hq (k.smooth i) (by simp) x h₀ h₁
  rw [← sub_const ((h.smooth i).comp (k.smooth i)) x (f i (u i x))]
  apply hh.trans
  have hl : ((j+1).factorial:ℝ) ≤ (n+1).factorial :=
    by exact_mod_cast Nat.factorial_le (Nat.succ_le_succ hj)
  exact mul_le_mul (mul_le_mul_of_nonneg_right hl (hc.1 i))
    (pow_le_pow_right₀ (le_add_of_nonneg_left (hd.1 i)) (Nat.succ_le_succ hj))
    (pow_nonneg (add_nonneg (hd.1 i) zero_le_one) _) (mul_nonneg (Nat.cast_nonneg _) (hc.1 i))

end Jets

end HaefligerThurston.ThinArray.Internal

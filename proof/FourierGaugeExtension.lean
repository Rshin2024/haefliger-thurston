import FourierGaugeBlend
/-!
# Bounded ambient extensions and barycentric combinations
-/
noncomputable section
namespace HaefligerThurston.Fourier.Gauge
open Rapid
open scoped Topology ContDiff NNReal

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {n m k r j : ℕ} {a b c d C : ℝ} {f : E → F} {x y : E → E}

open AffinePlot

def weight (i : Fin (m+1)) (t : Param m) := ThinArray.parameterCut m t * t i
lemma weight_smooth (i : Fin (m+1)) : ContDiff ℝ ∞ (weight i) :=
  (ThinArray.parameterCut m).contDiff.mul (contDiff_apply ℝ ℝ i)

def scalar (i : Fin (m+1)) (r : ℕ) :=
  (ThinArray.compact_size (weight_smooth i)
    (HasCompactSupport.mul_right (ThinArray.parameterCut m).hasCompactSupport) r).choose

lemma weight_bound (i : Fin (m+1)) (r : ℕ) : 0≤scalar i r ∧ Size (weight i) r (scalar i r) :=
  (ThinArray.compact_size (weight_smooth i)
    (HasCompactSupport.mul_right (ThinArray.parameterCut m).hasCompactSupport) r).choose_spec

def affineCost (m r : ℕ) (b : ℝ) := ∑ i : Fin (m+1), 2^r*scalar i r*b
lemma affine_nn (hb : 0≤b) (m r : ℕ) : 0 ≤ affineCost m r b :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (by positivity) (weight_bound _ _).1) hb

lemma scalar_size {u : E→ℝ} (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (a₀ : Size u r a) (b₀ : Size f r b) : Size (fun x => u x • f x) r (2^r*a*b) := by
  intro z j hj
  apply (norm_iteratedFDeriv_smul_le hu hf z (n:=j) (by simp)).trans
  have ha := (a₀ 0).nonneg
  have hb := (b₀ 0).nonneg
  have h : (∑ i ∈ Finset.range (j+1), (j.choose i:ℝ)) = 2^j :=
    by exact_mod_cast Nat.sum_range_choose j
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj) ha) hb)
  rw [←h,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have e := Finset.mem_range.mp hi
  exact mul_le_mul (mul_le_mul_of_nonneg_left (a₀ _ _ (by omega)) (by positivity))
    (b₀ _ _ (by omega)) (norm_nonneg _) (by positivity)

def Extension (d : ℝ) (B : ℕ→ℝ) (u : Point m→E→F) :=
  ∃ f : Param m × E → F, ContDiff ℝ ∞ f ∧
    (∀ r, Size f r (d * B r)) ∧ ∀ t : Point m, ∀ x, f (t.val,x) = u t x

namespace Extension
variable {u : Point m→E→F} {B D : ℕ→ℝ}

lemma mono (h : Extension d B u) (hd : 0≤d) (e : ∀ r, B r ≤ D r) : Extension d D u := by
  obtain ⟨f,hf,hb,hv⟩ := h
  exact ⟨_,hf,fun r => resize (hb r) le_rfl (mul_le_mul_of_nonneg_left (e _) hd),hv⟩

lemma const (hf : ContDiff ℝ ∞ f) (b : ∀ r, Size f r (d*B r)) :
    Extension d B (fun _ : Point m => f) := by
  let L := ContinuousLinearMap.snd ℝ (Param m) E
  exact ⟨f ∘ L,hf.comp L.contDiff,fun r => pre (L:=L)
    (ContinuousLinearMap.norm_snd_le ..) hf (b r),fun _ _ => rfl⟩

lemma zero (hd : 0≤d) (h : ∀ r, 0≤B r) :
    Extension d B (fun _ : Point m => (0:E→F)) := by
  apply const (f:=0) contDiff_const
  intro r x i _
  rw [show (0:E→F)=(fun _ => 0) from rfl,iteratedFDeriv_fun_zero,Pi.zero_apply,norm_zero]
  exact mul_nonneg hd (h _)

lemma barycentric {v : Fin (m+1)→Point m→E→F}
    (h : ∀ i, Extension d B (v i)) :
    Extension d (fun r => affineCost m r (B r))
      (fun t x => mix (fun i => v i t x) t.val) := by
  choose f hf hb he using h
  let L := ContinuousLinearMap.fst ℝ (Param m) E
  let w := fun (i : Fin (m+1)) (z : Param m × E) => weight i (L z) • f i z
  have hw (i) : ContDiff ℝ ∞ (w i) := ((weight_smooth i).comp L.contDiff).smul (hf i)
  refine ⟨∑ i, w i,?_,?_,?_⟩
  · rw [show (∑i, w i) = fun x => ∑i, w i x from funext fun _ => Finset.sum_apply ..]
    exact ContDiff.sum (fun _ _ => hw _)
  · intro r
    have h₀ := sum_size Finset.univ w (fun i => 2^r*scalar i r*(d*B r)) hw (fun i =>
      scalar_size ((weight_smooth i).comp L.contDiff) (hf i)
        (pre (L:=L) (ContinuousLinearMap.norm_fst_le ..) (weight_smooth i) (weight_bound i r).2)
        (hb i r))
    apply resize h₀ le_rfl
    dsimp only
    rw [affineCost,Finset.mul_sum]
    exact le_of_eq (Finset.sum_congr rfl (fun _ _ => by ring))
  · intro t x
    dsimp only
    rw [Finset.sum_apply,mix_apply]
    apply Finset.sum_congr rfl
    intro i _
    change (ThinArray.parameterCut m t.val * t.val i) • f i (t.val,x) = _
    rw [ThinArray.parameterCut_one,one_mul,he]

end Extension

end HaefligerThurston.Fourier.Gauge

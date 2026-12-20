import PlaceSpacetime
import ThinArrayParam

/-!
# Rapid address motions uniform in time

Choose u=exp(−D/2) in the compact-time profile. The joint estimate is
linear in u. When D dominates L this is rapid at L, hence the final
linear conjugation of cost exponential in L is harmless.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Rapid Shifts Set Metric Real Filter
open Assembly.Rates (Dominates)
open ThinArray (Joint Covers)

variable {I E T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T] {w D s : I → ℝ} {c : ℝ}

def powerScale (d : ℝ) := exp (-d/2)

lemma powerScale_range {d : ℝ} (hd : 0 ≤ d) : powerScale d ∈ Icc (-1:ℝ) 1 :=
  ⟨by unfold powerScale; linarith [exp_pos (-d/2)],exp_le_one_iff.mpr (by linarith)⟩

lemma powerScale_rapid (h : Dominates D w) : Assembly.Rates.Rapid w (fun i => powerScale (D i)) := by
  intro M hM
  apply Assembly.Rates.eventual zero_le_one
  filter_upwards [h (2*M) (by positivity)] with i hi
  rw [powerScale,one_mul,exp_le_exp]
  linarith

lemma powered [FiniteDimensional ℝ E] (h : Dominates D w) (hd : ∀ i, 0 ≤ D i)
    (K : ℝ) (hc : c ∈ Icc (0:ℝ) 1) (m : ℕ) :
    Decays w (fun i => tube E K hc m (powerScale (D i))) := by
  choose C hC hB using fun k => tube_rate (E:=E) K hc m k
  apply of_smooth
  refine ⟨fun _ => smooth_move _,fun k i => C k * powerScale (D i),?_,
    fun k => rate_scale (hC k) (powerScale_rapid h)⟩
  intro k i z
  have he := hB k _ (powerScale_range (hd i)) z
  rw [abs_of_pos (show 0 < powerScale (D i) from exp_pos _)] at he
  exact he

lemma profile_joint [FiniteDimensional ℝ E] (h : Dominates D w) (hd : ∀ i, 0 ≤ D i)
    (ht : Tendsto w cofinite atTop) (K : ℝ) (hc : c ∈ Icc (0:ℝ) 1) (m : ℕ) :
    Joint w (fun i t => profile E K hc m (powerScale (D i),t)) :=
  ⟨_,(powered (E:=E) h hd K hc m).both ht,fun _ _ _ => rfl⟩

def prolong (T : Type) [NormedAddCommGroup T] [NormedSpace ℝ T] (e : E ≃L[ℝ] E) :
    (T × E) ≃L[ℝ] (T × E) :=
  (ContinuousLinearEquiv.refl ℝ T).prodCongr e

lemma covers_linear {g : Diff (T × E)} {p : T → Diff E} (h : Covers g p) (e : E ≃L[ℝ] E) :
    Covers (linearChange (prolong T e) g) (fun t => linearChange e (p t)) := by
  intro t x
  change prolong T e (g • (t,e.symm x)) = (t,e (p t • e.symm x))
  rw [h]
  rfl

lemma prolong_norm (e : E ≃L[ℝ] E) :
    ‖(prolong T e).toContinuousLinearMap‖ ≤ ‖e.toContinuousLinearMap‖ + 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  change ‖(z.1,e z.2)‖ ≤ _
  rw [Prod.norm_def]
  refine max_le ((norm_fst_le z).trans
    (le_mul_of_one_le_left (norm_nonneg _) (by simp))) ?_
  exact (e.toContinuousLinearMap.le_opNorm z.2).trans
    (mul_le_mul (le_add_of_nonneg_right zero_le_one) (norm_snd_le _) (norm_nonneg _) (by positivity))

lemma prolong_moderate (e : I → E ≃L[ℝ] E) (hw : ∀ i, 0 ≤ w i)
    (h : Moderate w (fun i => ‖(e i).toContinuousLinearMap‖)) :
    Moderate w (fun i => ‖(prolong T (e i)).toContinuousLinearMap‖) := by
  obtain ⟨_,a,b,ha,hb,hc⟩ := h.add_one hw
  exact ⟨fun _ => norm_nonneg _,a,b,ha,hb,fun i => (prolong_norm _).trans (hc i)⟩

lemma joint_linear [ProperSpace T] [ProperSpace E] (e : I → E ≃L[ℝ] E)
    {f : I → T → Diff E} (h : Joint w f) (hw : ∀ i, 0 ≤ w i)
    (ha : Moderate w (fun i => ‖(e i).toContinuousLinearMap‖))
    (hb : Moderate w (fun i => ‖(e i).symm.toContinuousLinearMap‖)) :
    Joint w (fun i t => linearChange (e i) (f i t)) := by
  obtain ⟨g,hg,he⟩ := h
  exact ⟨_,vary_both (fun i => prolong T (e i)) hw hg (prolong_moderate _ hw ha)
    (prolong_moderate (fun i => (e i).symm) hw hb),fun i => covers_linear (he _) (e i)⟩

end HaefligerThurston.Placement

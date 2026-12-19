import AffinePlotPeriodicInput

/-!
# Affine lift on the distinguished sheet

For a based small input, torus extension commutes literally with affine
interpolation on the universal cover. Every translated support uses the
same displacement, with zero displacement outside their union.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Sheets
open Rapid Smooth Stairs Metric
open scoped ContDiff

variable {ι : Type} [Fintype ι] {n : ℕ}

lemma outside_copies (u : Pieces ι) (x : Space ι) (h : ∀ v : Deck ι, 1/8 ≤ dist x v.val) :
    action (extend u) x = x := by
  rw [extend_action]
  by_cases hx : Covered x
  · obtain ⟨v,hv⟩ := hx
    have he : x-v.val ∉ supportBall ι := by
      rw [supportBall,mem_ball_zero_iff,← dist_eq_norm]
      exact not_lt.mpr (h v)
    rw [repeat_near _ _ hv,fixes u _ he,add_sub_cancel]
  · exact repeat_off u.val hx

lemma translated_copy (u : Pieces ι) (v : Deck ι) (x : Space ι) (h : ‖x‖ < 1/3) :
    action (extend u) (v.val+x) = v.val + Rapid.act u.val x := by
  rw [action_deck,extend_near u h]

variable (v : Fin (n+1) → Pieces ι)
  (hs : SmallVertices (fun i => (v i).val)) (hb : (v (Fin.last n)).val = 1)

include hs hb in
lemma mixed_fixes (t : Point n) :
    Fixes (supportBall ι) ((affine (fun i => (v i).val)).val t) := by
  intro x hx
  have e (i) : (v i).val • x = x := fixes (v i) x hx
  change (affine _).val t • x = x
  rw [affine_action hs hb]
  simp only [e,mix_const]

def mixed (hs : SmallVertices (fun i => (v i).val)) (hb : (v (Fin.last n)).val = 1)
    (t : Point n) : Pieces ι :=
  ⟨_,mixed_fixes v hs hb t⟩

theorem mixed_extension (t : Point n) (x : Space ι) :
    action (extend (mixed v hs hb t)) x = mix (fun i => action (extend (v i)) x) t.val := by
  by_cases hx : Covered x
  · obtain ⟨u,hu⟩ := hx
    have e (i) : action (extend (v i)) x = u.val + (v i).val • (x-u.val) :=
      repeat_near _ u hu
    rw [extend_action,repeat_near _ _ hu]
    change u.val + (affine (fun i => (v i).val)).val t • (x-u.val) = _
    rw [affine_action hs hb]
    simp only [e,mix_apply,smul_add,Finset.sum_add_distrib,← Finset.sum_smul,weights,one_smul]
  · have e (w : Pieces ι) : action (extend w) x = x := repeat_off _ hx
    simp only [e,mix_const]

def joint (q : Param n × Space ι) := mix (fun i => action (extend (v i)) q.2) q.1

lemma joint_smooth : ContDiff ℝ ∞ (joint v) := by
  unfold joint
  simp_rw [mix_apply]
  apply ContDiff.sum
  intro i _
  exact ((contDiff_apply ℝ ℝ i).comp contDiff_fst).smul
    ((action_smooth _).comp contDiff_snd)

lemma joint_parameters (t : Point n) (x : Space ι) :
    joint v (t.val,x) = action (extend (mixed v hs hb t)) x :=
  (mixed_extension v hs hb t x).symm

end HaefligerThurston.AffinePlot.Sheets

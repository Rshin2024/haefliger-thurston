import ThinInternalDiagonal

/-!
# Truncating locally rapid displacements to narrow supports

First extend a displacement from any prescribed ball with no loss in
the rate. Then truncate to a box at the common witness. No uniform
bounds at spatial infinity are required.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Filter Real Set Metric
open scoped ContDiff

variable {I D P E F : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {a : Weight I} {w : Witness a} {R : ℝ}
  {u : I → E → F} {v : I → D × P → D × P}

lemma LocalRapid.extend [FiniteDimensional ℝ E] (h : LocalRapid w.val u) (hr : 0 ≤ R) :
    ∃ g : I → E → F, Field w g ∧ ∀ i, ∀ x ∈ closedBall (0:E) R, g i x = u i x := by
  let χ : ContDiffBump (0:E) := ⟨R+1,R+2,by linarith,by linarith⟩
  let f : E → E := fun x => χ x • x
  have hf : ContDiff ℝ ∞ f := χ.contDiff.smul contDiff_id
  have hk : HasCompactSupport f := χ.hasCompactSupport.smul_right
  have he (x : E) : f x ∈ closedBall (0:E) (R+2) := by
    rw [mem_closedBall_zero_iff]
    by_cases hx : ‖x‖ ≤ R+2
    · unfold f
      rw [norm_smul,Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans hx
    · unfold f
      rw [χ.zero_of_le_dist (by rw [dist_zero_right]; exact (lt_of_not_ge hx).le),
        zero_smul,norm_zero]
      linarith
  refine ⟨fun i => u i ∘ f,⟨fun i => (h.smooth i).comp hf,?_⟩,?_⟩
  · intro n
    obtain ⟨C,hC,hf'⟩ := compact_size hf hk n
    obtain ⟨c,hc,hu⟩ := h.bounds (R+2) (by linarith) n
    refine ⟨_,rate_scale (show 0 ≤ (n.factorial:ℝ)*(C+1)^n by positivity) hc,?_⟩
    intro i x j hj
    have hh := hu i _ (he x)
    have hD (l : ℕ) (hl : 1 ≤ l) (hl' : l ≤ j) :
        ‖iteratedFDeriv ℝ l f x‖ ≤ (C+1)^l :=
      (hf' x l (hl'.trans hj)).trans ((le_add_of_nonneg_right zero_le_one).trans
        (le_self_pow₀ (le_add_of_nonneg_left hC) (by omega : l ≠ 0)))
    apply (norm_iteratedFDeriv_comp_le (n:=j) (h.smooth i) hf (by simp) x
      (hh.mono hj le_rfl) hD).trans
    have h₁ : (j.factorial:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hj
    rw [mul_right_comm _ _ (c i)]
    exact mul_le_mul (mul_le_mul_of_nonneg_right h₁ hh.nonneg)
      (pow_le_pow_right₀ (le_add_of_nonneg_left hC) hj) (by positivity)
      (mul_nonneg (Nat.cast_nonneg _) hh.nonneg)
  · intro i x hx
    have hx' : x ∈ closedBall (0:E) χ.rIn :=
      closedBall_subset_closedBall (le_add_of_nonneg_right zero_le_one) hx
    simp [f,χ.one_of_mem_closedBall hx']

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

theorem LocalRapid.localize (h : LocalRapid w.val v) (hr : 0 ≤ R) :
    ∃ t : fixed w D P, ∀ᶠ i in cofinite,
      ∀ z ∈ box D P (w.val i) R, Rapid.act (row t i) z = z + v i z := by
  obtain ⟨u,hu,he⟩ := h.extend hr
  obtain ⟨S,c,hs,hc,hS⟩ := thin_cuttable a D P w R hr
  have hb : BoundedField (fun i z => c i z • u i z) := by
    filter_upwards [hS] with i hi
    obtain ⟨L,hL⟩ := hi.2.2
    exact ⟨L,fun z hz => by rw [hi.2.1 z (fun e => hz.not_ge (hL z e)),zero_smul]⟩
  obtain ⟨y,hy,hg⟩ := (hu.smul hc).realize hb
  have hm : (thinRegion a D P).Fits w y := by
    refine ⟨S,hs,?_⟩
    filter_upwards [hS,hg] with i hi hj
    intro z hz
    rw [hj,hi.2.1 z hz,zero_smul,add_zero]
  obtain ⟨x,hx,hk⟩ := compact_representative hy hm
  refine ⟨atRate hx,?_⟩
  filter_upwards [row_at hx,hk,hS,hg] with i hi hj hl hm
  intro z hz
  rw [hi]
  change (underlying I _ x i) z = _
  rw [hj,hm,hl.1 z hz,one_smul,he i z (box_ball (w.nonneg i) hr hz)]

end HaefligerThurston.ThinArray.Internal

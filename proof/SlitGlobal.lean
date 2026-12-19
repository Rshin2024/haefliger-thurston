import SlitInverseCost

/-!
# Global realization of rapid fields, including parameter-dependent inverses

There is no spatial or parameter support condition. One common finite
discard suffices for realization in the entire product.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Analysis
open Rapid Filter Set Real
open scoped NNReal ContDiff

variable {I E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  {a : Weight I} {w : Witness a} {u : I → E → E} {f : I → X × E → E}

lemma single [CompleteSpace E] {v : E → E} (h : ContDiff ℝ ∞ v)
    (he : ∀ z, ‖fderiv ℝ v z‖ ≤ 1/2) :
    ∃ g : Equiv.Perm E, ContDiff ℝ ∞ (⇑g) ∧ ContDiff ℝ ∞ (⇑g.symm) ∧
      ∀ z, g z = z + v z := by
  rcases subsingleton_or_nontrivial E with k|k
  · exact ⟨1,contDiff_id,contDiff_id,fun _ => k.elim _ _⟩
  let K : ℝ≥0 := ⟨1/2,by norm_num⟩
  have hK : K < 1 := by rw [← NNReal.coe_lt_coe];change (1:ℝ)/2 < 1;norm_num
  obtain ⟨A,hA,hf,hi⟩ := Factor.perturbation h hK (fun z => (NNReal.coe_le_coe).mp (he z))
  exact ⟨A.toEquiv,hf,hi,hA⟩

theorem realize [CompleteSpace E] (h : Field w u) :
    ∃ x : I → Equiv.Perm E, Fast w x ∧
      ∀ᶠ i in cofinite, ∀ z, x i z = z + u i z := by
  let good (i : I) := ∀ z, ‖fderiv ℝ (u i) z‖ ≤ 1/2
  have hg : ∀ᶠ i in cofinite, good i := by
    filter_upwards [h.small 1 (by norm_num : (0:ℝ) < 1/2)] with i hi
    exact fun z => by rw [← norm_iteratedFDeriv_one];exact hi z 1 le_rfl
  have choose (i) : ∃ g : Equiv.Perm E, ContDiff ℝ ∞ (⇑g) ∧ ContDiff ℝ ∞ (⇑g.symm) ∧
      (good i → ∀ z, g z = z + u i z) ∧ (¬good i → g = 1) := by
    by_cases e : good i
    · obtain ⟨g,h₀,h₁,h₂⟩ := single (h.smooth i) e
      exact ⟨g,h₀,h₁,fun _ => h₂,fun hn => (hn e).elim⟩
    exact ⟨1,contDiff_id,contDiff_id,fun p => (e p).elim,fun _ => rfl⟩
  choose x hx h₀ h₁ h₂ using choose
  have eq (i) (hi : good i) : drift x i = u i := by
    funext z
    rw [drift,h₁ i hi,add_sub_cancel_left]
  have out (i) (hi : ¬good i) : drift x i = 0 := by
    funext z
    rw [drift,h₂ i hi]
    exact sub_self _
  have hf : Field w (drift x) := by
    refine ⟨fun i => (hx i).sub contDiff_id,?_⟩
    intro n
    obtain ⟨b,hb,he⟩ := h.norm n
    refine ⟨b,hb,fun i => ?_⟩
    by_cases hi : good i
    · rw [eq i hi];exact he i
    rw [out i hi]
    exact fun z => (vanished (f:=(0:E → E)) (x:=z) (Eventually.of_forall (fun _ => rfl)) n).mono le_rfl (he i).nonneg
  have hd (i z) : ‖fderiv ℝ (drift x i) z‖ ≤ 1/2 := by
    by_cases hi : good i
    · rw [eq i hi];exact hi z
    rw [out i hi]
    change ‖fderiv ℝ (fun _ : E => (0:E)) z‖ ≤ _
    rw [fderiv_const_apply,norm_zero];norm_num
  exact ⟨x,⟨hf,inverse hf (fun i => (h₀ i).sub contDiff_id) hd⟩,hg.mono (fun i => h₁ i)⟩

theorem joint [CompleteSpace E] [CompleteSpace X] (h : Field w f) :
    ∃ x : I → Equiv.Perm (X × E), Fast w x ∧
      ∀ᶠ i in cofinite, ∀ t z, x i (t,z) = (t,z + f i (t,z)) := by
  obtain ⟨x,hx,he⟩ := realize (h.post (ContinuousLinearMap.inr ℝ X E))
  refine ⟨x,hx,?_⟩
  filter_upwards [he] with i hi
  intro t z
  rw [hi]
  exact Prod.ext (add_zero _) rfl

end HaefligerThurston.ThinArray.Slit.Analysis

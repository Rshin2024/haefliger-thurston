import ThinPlotExtension
import AffinePlotLifts

/-!
# Rapid joint estimates for barycentric interpolation of periodic lifts

The vertices need only have rapid differences from the background.
No compact spatial support assumption is needed. The result estimates
the whole simplex including derivatives in its parameter.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open AffinePlot AffinePlot.Sheets Smooth
open scoped ContDiff

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : Weight I} {w : Witness a} {n : ℕ}

lemma constant_field {u : I → E → E} (h : Field w u) :
    Extension w (fun i (_ : Point n) => u i) :=
  ⟨_,h.pre (ContinuousLinearMap.snd ℝ (Param n) E),Filter.Eventually.of_forall (fun _ _ _ => rfl)⟩

theorem barycentric {v : I → Fin (n+1) → E → E}
    (h : ∀ j, Field w (fun i => v i j)) :
    Extension w (fun i (t : Point n) x => mix (fun j => v i j x) t.val) := by
  let term := fun (j : Fin (n+1)) (i : I) (t : Point n) => t.val j • v i j
  have he (j : Fin (n+1)) : Extension w (term j) :=
    (constant_field (n:=n) (h j)).smul (contDiff_apply ℝ ℝ j)
  apply Extension.congr (Extension.sum Finset.univ term (fun j _ => he j))
  apply Filter.Eventually.of_forall
  intro i
  funext t x
  dsimp only
  rw [Finset.sum_apply,mix_apply]
  rfl

theorem barycentric_difference {v : I → Fin (n+1) → E → E} {g : I → E → E}
    (h : ∀ j, Field w (fun i => v i j - g i)) :
    Extension w (fun i (t : Point n) x => mix (fun j => v i j x) t.val - g i x) := by
  apply Extension.congr (barycentric (v:=fun i j => v i j - g i) h)
  apply Filter.Eventually.of_forall
  intro i
  funext t x
  simp only [Pi.sub_apply,mix_sub (fun j => v i j x) (fun _ => g i x),mix_const]

variable {ι : Type} [Fintype ι] {u : I → Fin (n+1) → Lifts ι} {v : I → Lifts ι}

theorem periodic_variation (h : ∀ j, Field w (fun i => action (u i j) - action (v i))) :
    Extension w (fun i (t : Point n) x => mix (fun j => action (u i j) x) t.val - action (v i) x) :=
  barycentric_difference (v:=fun i j => action (u i j)) (g:=fun i => action (v i)) h

theorem periodic_extension (h : ∀ j, Field w (fun i => displacement (u i j))) :
    Extension w (fun i (t : Point n) x => mix (fun j => action (u i j) x) t.val - x) :=
  barycentric_difference (v:=fun i j => action (u i j)) (g:=fun _ => id) h

theorem periodic_relative (h : ∀ j, Field w (fun i => displacement (u i j * (v i)⁻¹))) :
    Extension w (fun i (t : Point n) x =>
      mix (fun j => action (u i j) (action (v i)⁻¹ x)) t.val - x) :=
  periodic_extension (u:=fun i j => u i j * (v i)⁻¹) h

end HaefligerThurston.ThinArray

import MotionDeck

/-! The complete change of coordinates of a degree-zero arrow on
one component, expressed as a stable map followed by an oriented
linear change from the old frame to the new one. -/
noncomputable section
namespace HaefligerThurston.Motion
open Rapid Filter Real Set Metric ThinArray ThinArray.Internal
open scoped ContDiff RealInnerProductSpace
variable {I E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : I → E → F} {u : I → E → E} {a : Weight I} {n : ℕ} {b c : ℝ}

open Smooth Fourier Fourier.Slot
open Module
variable {ι : Type} [Fintype ι]


variable {o : ι} {q : Charts I (Space ι) F}

variable {q' : Charts I (Space ι) F} {e : Space ι ≃L[ℝ] ℝ × F}
    {L : I → Space ι ≃L[ℝ] Space ι}

namespace Arrow
open Fourier.Vertical
variable {X Y : Stage ι I} {r p : ℕ} (u : Actor a X Y r)

variable {u} {U : I → Axis ι}

open Placement.Linear

variable [FiniteDimensional ℝ F] {v : I → Space ι}

theorem factor (h : u.Placement) (k : Along q X) (p₁ : Positive q e) (p₂ : Positive q' e)
    (deck : ∀ i, q.normal i (v i)=0) (c : 0≤b) (w : ∀ i, ‖v i‖≤b)
    (low : ∀ b : Weight I, Lower b ℝ F (p+1)) :
    Oriented a (ratio q q' u.L) ∧
    ∃ φ : I → Spatial (ℝ × F), Stable a (p+1) φ ∧
      ∀ i z, q'.frame i (value u i (z+v i)) =
        ratio q q' u.L i ((φ i).perm (q.frame i z)) := by
  obtain ⟨_,hc,t⟩ := norms u
  obtain ⟨ψ,eψ,tψ⟩ := transverse_translation deck c w a low
  obtain ⟨φ,eφ,tφ⟩ := split_actor h k low
  refine ⟨oriented p₁ p₂ (preserves h) hc t a,_,eφ.after eψ,fun i z => ?_⟩
  change _ = ratio q q' u.L i ((φ i).perm ((ψ i).perm (q.frame i z)))
  rw [tψ]
  have b := tφ i (z+v i)
  have y := congrArg (q.frame i).symm b
  simp only [ratio,ContinuousLinearEquiv.trans_apply,ContinuousLinearEquiv.symm_apply_apply] at y
  exact congrArg (q'.frame i) y

end Arrow
end HaefligerThurston.Motion

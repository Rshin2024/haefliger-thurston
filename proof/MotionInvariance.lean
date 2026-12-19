import MotionSquare

/-! The chart-change relation on the homology of projected arrays.
The hypotheses require actual cycles on both sides and vanishing only
in strictly lower degrees. -/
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


def position (u : Actor a X Y r) (v : I → Space ι) (i : I) : Spatial (Space ι) where
  perm := (Equiv.addRight (v i)).trans (value u i)
  smooth := by
    have g : ContDiff ℝ ∞ (⇑(value u i)) := by
      rw [show ⇑(value u i) = u.L i ∘ (fun z => z+shift u i z) from funext (value_eq u i)]
      exact (u.L i).contDiff.comp (contDiff_id.add ((bounded u).smooth i))
    exact g.comp (contDiff_id.add contDiff_const)
  inverse := by
    have h : ContDiff ℝ ∞ (⇑(value u i).symm) := by
      have z := u.regular.reverse.1 i
      have e : ⇑(value u i).symm =
          fun x => inverseAt u.L u.g i x + (u.L i).symm x := by
        funext x
        rw [inverseAt,sub_add_cancel];rfl
      rw [e]
      exact z.add (u.L i).symm.contDiff
    exact h.sub contDiff_const

lemma position_val (i : I) (x : Space ι) :
    (position u v i).perm x = value u i (x+v i) := rfl

theorem invariance (h : u.Placement) (k : Along q X) (p₁ : Positive q e) (p₂ : Positive q' e)
    (deck : ∀ i, q.normal i (v i)=0) (c : 0≤b) (w : ∀ i, ‖v i‖≤b)
    (low : ∀ r : Weight I, Lower r ℝ F (p+1))
    (thin : ∀ r : Weight I, Lower r (ℝ × F) Comparison.Trivial (p+1))
    (x y : (slots a ℝ F).Q.cycles (p+1))
    (z : I → (ordinary (Space ι)).A)
    (old : ∀ i, x.val i = (linearMap (q.frame i)).linear (z i))
    (new : ∀ i, y.val i = (linearMap (q'.frame i)).linear
      ((position u v i).ordinaryMap.linear (z i))) :
    (slots a ℝ F).Q.cls (p+1) y = (slots a ℝ F).Q.cls (p+1) x := by
  obtain ⟨a,φ,g,s⟩ := factor h k p₁ p₂ deck c w low
  apply Eq.trans (Comparison.directions a low thin (g.projected.cyc _ x) y _)
  · rw [←Assembly.ChainMap.map_cls,g.project_identity]
  intro i
  change y.val i = (linearMap (ratio q q' u.L i)).linear ((φ i).ordinaryMap.linear (x.val i))
  rw [old,new]
  exact linear_square _ _ _ _ _ (s i) _

end Arrow
end HaefligerThurston.Motion

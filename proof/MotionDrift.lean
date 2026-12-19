import MotionAxis

/-! The longitudinal displacement remains rapid under removal of
the linear ratio, in all fixed orders. -/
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


lemma rapid (h : u.Placement) (f : Along q X) :
    LocalRapid a.val (fun i => q.normal i ∘ shift u i) := by
  refine ⟨fun i => (q.normal i).contDiff.comp ((bounded u).smooth i),?_⟩
  intro R _ n
  obtain ⟨B,hB,v⟩ := norms u
  obtain ⟨w,e⟩ := h.narrow
  obtain ⟨C,c⟩ := e n
  refine ⟨_,rate_scale (mul_nonneg hB (abs_nonneg C)) w.exponential,?_⟩
  intro i z _ k hk
  obtain ⟨s,hs,t,b⟩ := scalar u f i (v i).2
  have a₀ := c i _ (f.used i)
  rw [f.unit,mul_one] at a₀
  have sm : ContDiff ℝ ∞ (fun x => ⟪q.axis i 1,offsetAt u.L u.g i x⟫) :=
    contDiff_const.inner ℝ ((offset u).smooth i)
  rw [b,iteratedFDeriv_const_smul_apply (sm.of_le (by simp)).contDiffAt,norm_smul,
    Real.norm_of_nonneg hs,mul_assoc]
  exact mul_le_mul t ((a₀ z k hk).trans (mul_le_mul_of_nonneg_right
    (le_abs_self _) (exp_pos _).le)) (norm_nonneg _) hB

open Placement.Linear
variable [FiniteDimensional ℝ F]

theorem split_actor (h : u.Placement) (k : Along q X)
    (low : ∀ r : Weight I, Lower r ℝ F (p+1)) :
    ∃ φ : I → Spatial (ℝ × F), Stable a (p+1) φ ∧
      ∀ i x, q.frame i (value u i x) =
        ratio q q u.L i ((φ i).perm (q.frame i x)) := by
  obtain ⟨φ,v,e⟩ := q.stable (invariant u k) (rapid h k) (bounded u) h.small low
  refine ⟨φ,v,fun i x => ?_⟩
  rw [value_eq u i x,e]
  simp [ratio]

end Arrow
end HaefligerThurston.Motion

import FourierGraphColors
/-!
# Smooth unwrapped permutations with controlled joint spatial derivatives
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

namespace Sheet
open Filter
variable {a b : ι→ℝ} {ρ : ℝ}
  {w : (ι→ℤ)→X} {G : X→Point n→Lifts ι}

variable {P : X→Point n→Actual ι}

def paste (a : ι→ℝ) (w : (ι→ℤ)→X) (P : X→Point n→Actual ι) (t : Point n) :=
  stitch a w (fun i => action (localLift (P i) t))

lemma shift_paste (t : Point n) :
    paste a w P t-id = stitch a w (fun i => displacement (localLift (P i) t)) := rfl

lemma glued (u : ∀ i, Controlled d A (G i)) (h : 0<ρ) (e : ρ≤1/4)
    (v : ∀ t, Agree a ρ (fun i => displacement (G i t))) (w : (ι→ℤ)→X) :
    Gauge.Extension d (charge a h e A) (fun t => stitch a w (fun i => displacement (G i t))) := by
  unfold Controlled Gauge.Extension at u
  choose U hs hv hu using u
  refine ⟨patch a ρ U w,?_,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    exact (local_smooth a h e hs _ _).contDiffAt.congr_of_eventuallyEq (patch_near h e z)
  · intro r z j hj
    rw [((patch_near (a:=a) (U:=U) (w:=w) h e z).iteratedFDeriv (𝕜:=ℝ) j).eq_of_nhds]
    exact local_size a h e r hs (fun i => hv i r) _ _ z j hj
  · intro t x
    change U _ _ + mask a ρ x • (U _ _- U _ _) = _
    simp only [hu,stitch]
    by_cases hy : project x∈seam a ρ
    · have eq := v t x hy (w (index a x)) (w 0)
      dsimp only at eq
      rw [eq,sub_self,smul_zero,add_zero]
    · rw [mask_one hy,one_smul];abel

namespace Colors
variable (c : Colors a ρ d A P) (h : 0<ρ) (e : ρ≤1/4) (w : (ι→ℤ)→X)
include c h

lemma smooth (t : Point n) : ContDiff ℝ ∞ (paste a w P t) :=
  (c.agree t).smooth h (fun _ => action_smooth _)

lemma size (t : Point n) (r : ℕ) : Size (paste a w P t-id) r (d*A r) :=
  (c.increments t).size h (fun i => (Tame.size _ _).mono le_rfl ((c.actors i).slice t r))

include e

theorem ambient_bound :
    Gauge.Extension d (charge a h e A) (fun t => paste a w P t-id) :=
  glued c.actors h e c.increments w

theorem unwrap [Nonempty ι] :
    ∃ x : Point n→Equiv.Perm (Space ι),
      (∀ t, ⇑(x t)=paste a w P t) ∧
      (∀ t, ContDiff ℝ ∞ (⇑(x t)) ∧ ContDiff ℝ ∞ (⇑(x t)⁻¹) ∧ Positive (⇑(x t))) ∧
      Gauge.Extension d (charge a h e A) (fun t => ⇑(x t)-id) := by
  have hs (t : Point n) := (c.size h w t 1).mono le_rfl (c.small.trans (by norm_num : (1:ℝ)/4≤1/2))
  choose x hx hi using fun t => Gauge.perturb (c.smooth h w t) (hs t)
  refine ⟨fun t => (x t).toEquiv,hx,?_,?_⟩
  · intro t
    change ContDiff ℝ ∞ (⇑(x t)) ∧ ContDiff ℝ ∞ (⇑(x t).symm) ∧ Positive (⇑(x t))
    rw [hx]
    exact ⟨c.smooth h w t,hi t,Gauge.perturb_positive (c.smooth h w t) (hs t)⟩
  · change Gauge.Extension _ _ (fun t => ⇑(x t)-id)
    simp_rw [hx]
    exact c.ambient_bound h e w

end Colors
end Sheet

end HaefligerThurston.Fourier.Graph

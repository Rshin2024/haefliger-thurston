import FourierGraphSeams
/-!
# Action through collars and invariance under a reserved translation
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

open scoped RealInnerProductSpace
open Tower.Mix Prefix.Torus
variable {P : X→Point n→Actual ι} {u : Point n→Lifts ι} {y : Point n→Actual ι}

lemma actor_lift (h : Smooth d A (normalizeAt p)) (e : d*A 1≤1/4)
    (v : ∀ t, (torus ι).ρ (u t)=y t)
    (low : ∀ t, torusGauge (u t) 1≤ε) (fit : ε+d*A 1+ε≤1/4) (t : Point n) :
    localLift (fun s => y s*p s) t = u t * localLift p t * (u (corner 0))⁻¹ := by
  obtain ⟨q,a⟩ := canonical h e
  have hs : SmallLift (u t*localLift p t*(u (corner 0))⁻¹) :=
    (close_mul (close_mul (close (low _)) (close (q.slice _ 1))) (close_rev (close (low _)))).mono fit
  apply (torus ι).selected_eq hs
  simp only [normalizeAt,map_mul,map_inv,a,v,mul_inv_rev,mul_assoc]

theorem actor (h : Colors a ρ d A P) (v : ∀ t, (torus ι).ρ (u t)=y t)
    (low : ∀ t, torusGauge (u t) 1≤ε) (fit : ε+d*A 1+ε≤1/4)
    (small : ε≤ρ) (w : (ι→ℤ)→X) (t : Point n) (x : Space ι) :
    paste a w (fun i s => y s*P i s) t x =
      action (u t) (paste a w P t (action (u (corner 0))⁻¹ x)) := by
  change action (localLift (fun s => y s*P (w (index a x)) s) t) x = _
  rw [actor_lift (h.each _) h.small v low fit,action_mul,Function.comp_apply,
    action_mul,Function.comp_apply]
  have hv : ‖action (u (corner 0))⁻¹ x-x‖ ≤ ρ :=
    (close_rev (close (low _)) x).trans small
  rw [shift hv (h.agree t) w]

lemma changed_displacement (x : Space ι) (t : Point n)
    (f : (ι→ℤ)→X) (P : X→Point n→Actual ι) :
    paste a f P t x =
      x + (paste b f P t (change a b x) - change a b x) := by
  rw [deck_change];abel

omit [Fintype ι] in
lemma on_reserved (x : Space ι) (i : ι) (e : a i=b i) :
    (change a b x - x) i=0 := by
  rw [PiLp.sub_apply,unchanged e,sub_self]

lemma orthogonal (x v : Space ι) (e : ∀ i, a i ≠ b i → v i = 0) :
    ⟪v, change a b x - x⟫ = 0 := by
  rw [PiLp.inner_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : a i=b i
  · rw [on_reserved _ _ h,inner_zero_right]
  · rw [e i h,inner_zero_left]

end Sheet

end HaefligerThurston.Fourier.Graph

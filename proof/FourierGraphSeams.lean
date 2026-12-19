import FourierGraphUnwrap
/-!
# Reindexing and normalizing through a seam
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

open Tower.Mix Prefix.Torus
variable {P : X→Point n→Actual ι} {t : Point n} {x y : Space ι}

lemma deck_change (a b : ι→ℝ) (w : (ι→ℤ)→X) (P : X→Point n→Actual ι)
    (t : Point n) (x : Space ι) :
    paste b w P t (change a b x) - change a b x = paste a w P t x-x := by
  let z : Deck ι := ⟨change a b x-x,period_fiber (preserve a b x)⟩
  have he : change a b x = z.val+x := (sub_add_cancel _ _).symm
  rw [paste,paste,stitch,stitch,keeps,he,action_deck _ z,add_sub_add_left_eq_sub]

lemma shift (h : ‖y-x‖≤ρ) (e : Agree a ρ (fun i => action (localLift (P i) t)))
    (w : (ι→ℤ)→X) :
    action (localLift (P (w (index a x))) t) y=paste a w P t y := by
  rcases crossing a h with b|b
  · rw [b];rfl
  exact e _ b _ _

lemma close {u : Lifts ι} (h : torusGauge u 1≤ρ) : Near ρ (action u) id :=
  fun x => ((Tame.size u 1 x).value).trans h

lemma close_rev {u : Lifts ι} (h : Near ρ (action u) id) : Near ρ (action u⁻¹) id := by
  intro x
  change ‖AffinePlot.Sheets.displacement u⁻¹ x‖ ≤ _
  rw [Tower.inverse_value,norm_neg]
  exact h _

lemma close_mul {g h : Lifts ι} (v : Near ρ (action g) id) (z : Near ε (action h) id) :
    Near (ρ+ε) (action (g*h)) id :=
  Near.trans (fun x => v (action h x)) z

lemma face_lift (h : Smooth d A (normalizeAt p)) (e : d*A 1≤1/8)
    (f : Point m→Point n) (t : Point m) :
    localLift (p ∘ f) t = localLift p (f t) * (localLift p (f (corner 0)))⁻¹ := by
  obtain ⟨q,a⟩ := canonical h (e.trans (by norm_num))
  have low (s) := close (q.slice s 1)
  have hs : SmallLift (localLift p (f t) * (localLift p (f (corner 0)))⁻¹) :=
    (close_mul (low _) (close_rev (low _))).mono (by linarith)
  apply (torus ι).selected_eq hs
  simp only [normalizeAt,map_mul,map_inv,a,Function.comp_apply,mul_inv_rev,inv_inv,
    ←mul_assoc,inv_mul_cancel_right]

lemma face (h : Colors a ρ d A P) (he : d*A 1 ≤ 1/8) (small : d*A 1 ≤ ρ)
    (w : (ι→ℤ)→X) (f : Point m→Point n) (t : Point m) (x : Space ι) :
    paste a w (fun i => P i ∘ f) t (paste a w P (f (corner 0)) x) =
      paste a w P (f t) x := by
  let y := paste a w P (f (corner 0)) x
  have hv : ‖x-y‖≤ρ := by
    rw [norm_sub_rev]
    exact (close (((h.actors _).slice (f (corner 0)) 1).trans small)) x
  have eq (z) := shift hv (h.agree z) w
  change action (localLift (P (w (index a y)) ∘ f) t) y = _
  rw [face_lift (h.each _) he,action_mul,Function.comp_apply]
  have a₀ : action (localLift (P (w (index a y))) (f (corner 0))) x = y := eq _
  exact (congrArg (fun z => action (localLift (P (w (index a y))) (f t))
    (action (localLift (P (w (index a y))) (f (corner 0)))⁻¹ z)) a₀.symm).trans
      (by rw [action_inv,eq])

end Sheet

end HaefligerThurston.Fourier.Graph

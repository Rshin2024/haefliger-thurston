import FourierVerticalRaw
import FullSlotPacketScreen
/-!
# Normalization and lift uniqueness through a shuffle of a genuine actor and a palette
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

namespace OnPaint
open Graph Graph.Color
open scoped Diagram
variable {M : Graph.Model ι (Fin (r+1))} {P : Sheets.Paint ι n}
    {g : Point r→Lifts ι} {α : ι→ℝ} {L R : Space ι≃L[ℝ]Space ι}
    {E : Set (Graph.Ω ι)} {U : Point n→Equiv.Perm (Space ι)}

lemma combination {p : Point n→Actual ι} (u : Graph.Smooth d A (normalizeAt p))
    (v : ∀ q, (torus ι).ρ (g q)=Graph.sample M id q)
    (low : ∀ q, torusGauge (g q) 1≤ε) (h : d*A 1≤1/4)
    (fit : ε+d*A 1+(ε+d*A 1)≤1/4)
    (f : Point m→Point r) (w : Point m→Point n) (t : Point m) :
    Sheet.localLift (fun q => Graph.sample M id (f q)*p (w q)) t =
      (g (f t)*Sheet.localLift p (w t))*
        (g (f (corner 0))*Sheet.localLift p (w (corner 0)))⁻¹ := by
  obtain ⟨a,b⟩ := Sheet.canonical u h
  have k (q) := Sheet.close_mul (Sheet.close (low (f q))) (Sheet.close (a.slice (w q) 1))
  apply (torus ι).selected_eq
  · exact (Sheet.close_mul (k t) (Sheet.close_rev (k (corner 0)))).mono fit
  simp only [normalizeAt,map_mul,map_inv,v,b,mul_inv_rev,inv_inv,←mul_assoc,
    inv_mul_cancel_right]

lemma plots_join (M : Graph.Model ι (Fin (r+1))) (P : Sheets.Paint ι n)
    (s : Fin (m+1)→(Fin (r+1)×Fin (n+1))) :
    plots ((Color.join M P).pull s) =
      fun j q => Graph.sample M id (bary (corner ∘ (Prod.fst ∘ s)) q)*
        plots P j (bary (corner ∘ (Prod.snd ∘ s)) q) := by
  have c := Graph.sample_map M id (Prod.fst ∘ s)
  have d := funext (plots_pull P (Prod.snd ∘ s))
  change (fun j q => Graph.sample M (Prod.fst ∘ s) q*plots (P.pull (Prod.snd ∘ s)) j q)=_
  rw [d]
  exact funext fun j => funext fun t => congrArg
    (· * plots P j (bary (corner ∘ (Prod.snd ∘ s)) t)) (congrFun c t)

lemma paste_action (e : Sheet.Colors α ρ d A (plots P))
    (v : ∀ q, (torus ι).ρ (g q)=Graph.sample M id q)
    (low : ∀ q, torusGauge (g q) 1≤ε)
    (fit : ε+d*A 1+(ε+d*A 1)≤1/4) (b : ε+d*A 1≤ρ)
    (f : Point m→Point r) (w : Point m→Point n) (t : Point m) (z : Space ι) :
    Sheet.paste α Sheet.color (fun j q => Graph.sample M id (f q)*plots P j (w q)) t
      (action (g (f (corner 0))) (Sheet.paste α Sheet.color (plots P) (w (corner 0)) z)) =
    action (g (f t)) (Sheet.paste α Sheet.color (plots P) (w t) z) := by
  let S := Sheet.paste α Sheet.color (plots P)
  let o := corner (0 : Fin (m+1))
  let y := action (g (f o)) (S (w o) z)
  let j := Sheet.color (Sheet.index α y)
  have hy : ‖z-y‖≤ρ := by
    rw [norm_sub_rev]
    exact (Sheet.close_mul (Sheet.close (low (f o)))
      (Sheet.close ((e.actors (Sheet.color (Sheet.index α z))).slice (w o) 1)) z).trans b
  have h (q : Point n) : action (Sheet.localLift (plots P j) q) z=S q z :=
    Sheet.shift hy (e.agree q) Sheet.color
  have w₀ : action (g (f o)*Sheet.localLift (plots P j) (w o)) z=y := by
    rw [action_mul,Function.comp_apply,h]
  change action (Sheet.localLift (fun q => Graph.sample M id (f q)*plots P j (w q)) t) y=_
  rw [combination (e.each j) v low e.small fit,action_mul,Function.comp_apply]
  have h₀ : action (g (f o)*Sheet.localLift (plots P j) (w o))⁻¹ y=z :=
    (congrArg (action _⁻¹) w₀.symm).trans (action_inv _ _)
  rw [h₀,action_mul,Function.comp_apply,h]

end OnPaint

end HaefligerThurston.Fourier.Vertical

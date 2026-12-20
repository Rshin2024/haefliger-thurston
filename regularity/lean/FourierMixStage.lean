import FourierMixAlphabet
/-!
# Feeding a valid current tower state directly to mixed local contraction

All constants in the signed estimates are fixed before the adaptive
order search. The preparation left to the chain construction is the
list of preliminary letters with the usual low and same-order bounds.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets Real Filter
open scoped Topology
universe v

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {n k K i D m r h A d p L : ℕ} {U V : Set (Lifts ι)}
  {t : Bootstrap.Parameters} {X : Bootstrap.Tower t}
  {z : Profile} {c : ℕ→ℝ} {θ α β W δ : ℝ}

lemma initial_time (t : Bootstrap.Parameters) (z : Profile) (D A : ℕ)
    (he : β<α) (ha : 0<α) (ht : 0<θ) :
    ∀ᶠ T in atTop, Early t α β θ T ∧ Budget A (threshold z D) T ∧
      exp (-α*T) ≤ threshold z D := by
  have h : Tendsto (fun T : ℝ => exp (-α*T)) atTop (𝓝 0) := by
    simpa only [neg_mul,Function.comp_def,id_eq] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
  exact (early t he ht).and ((budget_eventually A (threshold_pos _ _)).and
    (h.eventually_le_const (threshold_pos _ _)))

variable {E : Type v} {B : Problem ι E} {a : Bootstrap.Seed t E} {s : Bootstrap.Stage E}

lemma view_w (hz : i=0 → s=a.start) :
    (a.view s).w i = s.w := by
  by_cases e : i=0
  · subst i;rw [hz rfl];simp [Bootstrap.Seed.view,Bootstrap.Seed.asTower]
  · simp [Bootstrap.Seed.view,Bootstrap.Seed.asTower,e]

namespace Design
variable [Nonempty ι] (q : Design ι t n d k h p z D α β θ W)

theorem stage (init : B.Start a A α β θ (threshold z D))
    (hc : ∀ r, 1 ≤ c r) (ha : 0≤α) (hd : exp (-α*a.T₀) ≤ threshold z D)
    (ht : ∀ r, t.r₀≤r → reserve ι n z D (signedCost ι c) r ≤ a.c r)
    (code : Recipe ι n p z)
    (hz : i=0 → s=a.start) (u : B.Input a A α i s) (ok : (a.view s).Ready i)
    (w : log (2+(L:ℝ))/W ≤ s.w)
    (hv : Base (a.view s) i V (threshold z D) c) :
    ∃ y : Permit (q.setup ok) (assembled B s V) z (tariff ι n p z D ((a.view s).H i) L) D p,
      Output ok q.radius (carry t) y := by
  have hs := u.prepare q.toMargins (threshold_pos _ _) ((threshold_le _ _).trans (by norm_num))
    init.budget init.time hz ok
  have hy := assemble hz u hs hc ha hd hv ht
  apply q.consume ok code hy
  · change Early t α β θ (t.κ^0*a.T₀)
    rw [pow_zero,one_mul];exact init.time
  · rwa [view_w hz]

end Design
end HaefligerThurston.Fourier.Tower.Mix

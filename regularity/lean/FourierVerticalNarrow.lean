import FourierVerticalRegular
/-!
# Compressed translations at every order and the small isotopy after removing the linear ratio
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

open HaefligerThurston.Paths
open scoped Diagram
variable {J : Type} [DecidableEq ι] [Nonempty ι]
    {p : Bootstrap.Parameters} {Q : Tower.Round.Plan ι p} {τ : Tower.Trace Q J}
    {L : Tower.Levels τ.family} {t l b' : ℕ} {R : Gauge.Rates}
    {P : Paths.Packet τ L t R l b' I}
    {u : ∀ i, (P.run i).Key} {k : I→Paths.Manual.Symbol ι}

variable {g : I→Point r→Lifts ι} {A₀ : Screen P P.key} {B₀ : Screen P u}
namespace Offer

variable (h : Offer P u k r g)
include h

lemma transverse (i : I) (z : Space ι) (s : Point r) :
    (ratioOf P u i).symm (physical P u g i s z-ratioOf P u i z)=
      P.compression i (displacement (g i s) z) := by
  rw [h.forward]
  change P.compression i (((P.run i).compress (u i)).symm
    (((P.run i).compress (u i)) _))=_
  rw [ContinuousLinearEquiv.symm_apply_apply]

lemma small_after (i : I) (z : Space ι) :
    ‖fderiv ℝ ((ratioOf P u i).symm ∘ offsetAt (ratioOf P u) (physical P u g) i) z‖ ≤ 1/8 := by
  let q := g i (AffinePlot.last r)
  have v : (ratioOf P u i).symm ∘ offsetAt (ratioOf P u) (physical P u g) i =
      (P.compression i).toContinuousLinearMap ∘ displacement q := funext fun z => h.transverse i z _
  rw [v]
  exact ((Gauge.post (P.certified i).contraction.1 (AffinePlot.Sheets.regular q).smooth
    (Tame.size q 1) z).next.value).trans ((h.small i _).trans (allowance_small _))

theorem projected (n : ℕ) :
    ∃ C : ℝ, ∀ i s v, v∈P.axisSpace i →
      Rapid.Size (fun z => ⟪v,physical P u g i s z-ratioOf P u i z⟫) n
        (C*exp (-P.witness.val i)*‖v‖) := by
  obtain ⟨C,c⟩ := h.smooth n
  refine ⟨C,fun i s v hv => ?_⟩
  obtain ⟨_,_,_,_,a,_,d⟩ := (P.certified i).event_frame (h.used i)
  let M := (innerSL ℝ v).comp ((P.run i).compress (u i)).toContinuousLinearMap
  have hm : ‖M‖ ≤ exp (-P.witness.val i)*‖v‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro z
    change ‖⟪v,((P.run i).compress (u i)) z⟫‖≤_
    rw [Real.norm_eq_abs,Paths.Run.compress,d.finish.direction (d.blocks hv),abs_mul,
      abs_of_pos (exp_pos _),mul_assoc]
    exact mul_le_mul (exp_le_exp.mpr (neg_le_neg (a.trans d.finish.level)))
      (abs_real_inner_le_norm _ _) (abs_nonneg _) (exp_pos _).le
  have e : (fun z => ⟪v,physical P u g i s z-ratioOf P u i z⟫) =
      M ∘ displacement (g i s) := by funext z;rw [h.forward];rfl
  rw [e]
  intro z j e
  apply (M.norm_iteratedFDeriv_comp_left (AffinePlot.Sheets.regular (g i s)).smooth.contDiffAt
    (by simp)).trans
  rw [mul_assoc C,mul_comm C]
  exact mul_le_mul hm ((Tame.size _ _ _ _ e).trans (c i s).1)
    (norm_nonneg _) (by positivity)

lemma narrow :
    ∃ C : ℝ, ∀ i s z v, v∈P.axisSpace i →
      |⟪v,physical P u g i s z-ratioOf P u i z⟫| ≤ C*exp (-P.witness.val i)*‖v‖ := by
  obtain ⟨C,hc⟩ := h.projected 0
  exact ⟨C,fun i s z v hv => by rw [←Real.norm_eq_abs];exact (hc i s v hv z).value⟩

end Offer

end HaefligerThurston.Fourier.Vertical

import FourierVerticalFormula
/-!
# Uniform background estimates and rapid based variation through the actual frames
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

lemma direct_bound (n : ℕ) :
    ∃ C : ℝ, ∀ i s,
      Rapid.Size (((P.run i).compress (u i)).toContinuousLinearMap ∘ displacement (g i s)) n C := by
  obtain ⟨C,c⟩ := h.smooth n
  exact ⟨C,fun i s => Gauge.post ((P.certified i).next (h.used i)).contraction.1
    (AffinePlot.Sheets.regular _).smooth ((Tame.size _ _).mono le_rfl (c i s).1)⟩

lemma direct : Uniform (offsetAt (ratioOf P u) (physical P u g)) := by
  have e (i) : offsetAt (ratioOf P u) (physical P u g) i=
      ((P.run i).compress (u i)).toContinuousLinearMap ∘ displacement (g i (AffinePlot.last r)) :=
    funext (h.forward i _)
  constructor
  · intro i;rw [e];exact ((P.run i).compress (u i)).toContinuousLinearMap.contDiff.comp (AffinePlot.Sheets.regular _).smooth
  intro n
  obtain ⟨C,c⟩ := h.direct_bound n
  exact ⟨C,fun i => by rw [e];exact c i _⟩

lemma reverse_bound : Uniform (inverseAt (ratioOf P u) (physical P u g)) := by
  let M := fun i => (ratioOf P u i).symm.toContinuousLinearMap
  let q := fun i => (g i (AffinePlot.last r))⁻¹
  have e (i) : inverseAt (ratioOf P u) (physical P u g) i=
      (P.compression i).toContinuousLinearMap ∘ (displacement (q i) ∘ M i) :=
    funext (h.reverse i _)
  have v (i) := (AffinePlot.Sheets.regular (q i)).smooth.comp (M i).contDiff
  constructor
  · intro i;rw [e];exact (P.compression i).toContinuousLinearMap.contDiff.comp (v i)
  intro n
  obtain ⟨C,c⟩ := h.smooth n
  let b := exp ((Q.d:ℝ)+2)
  have hb : 1≤b := Real.one_le_exp_iff.mpr (by positivity)
  refine ⟨C*b^n,fun i => ?_⟩
  rw [e]
  apply Gauge.post (P.certified i).contraction.1 (v i)
  have a : ‖M i‖ ≤ b := ((P.certified i).ratio_cost (h.used i)).2
  have d : Rapid.Size (displacement (q i)) n C :=
    (Tame.size _ _).mono le_rfl (c i _).2
  intro z j l
  apply (Spectrum.precompose (AffinePlot.Sheets.regular (q i)).smooth (M i) j z).trans
  exact mul_le_mul (d _ _ l)
    ((pow_le_pow_left₀ (norm_nonneg _) a _).trans (pow_le_pow_right₀ hb l))
    (by positivity) (d 0).nonneg

lemma moderate : Rapid.Moderate P.witness.val
    (fun i => ‖((P.run i).compress (u i)).symm.toContinuousLinearMap‖) := by
  refine ⟨fun _ => norm_nonneg _,1,Paths.Packet.constant Q,zero_le_one,
    (Paths.Packet.constant_pos _).le,fun i => ?_⟩
  obtain ⟨_,_,_,_,_,b,v⟩ := (P.certified i).event_frame (h.used i)
  rw [one_mul]
  exact v.finish.reverse_cost.trans (Real.exp_le_exp.mpr (b.trans (P.high_le i)))

lemma regular : Regular P.weight (ratioOf P u) (physical P u g) := by
  refine ⟨h.direct,h.reverse_bound,⟨_,fun i => (P.certified i).ratio_cost (h.used i)⟩,?_,?_⟩
  · intro i
    rw [physical_relative]
    exact push_valid (h.finite i) _
  refine ⟨P.witness,?_⟩
  simp_rw [physical_relative]
  have a : Rapid.Moderate P.witness.val
      (fun i => ‖((P.run i).compress (u i)).toContinuousLinearMap‖) := by
    refine ⟨fun _ => norm_nonneg _,1,0,zero_le_one,le_rfl,fun i => ?_⟩
    rw [zero_mul,Real.exp_zero,one_mul]
    exact ((P.certified i).next (h.used i)).contraction.1
  exact push_series (F:=fun i t => (motion g i t).val) _ a h.moderate h.variation

end Offer

end HaefligerThurston.Fourier.Vertical

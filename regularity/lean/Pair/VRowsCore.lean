import Pair.VEnvelope
import Pair.VExceptional

/-! # Passing from averaged energies to the hypotheses of column selection -/
noncomputable section
namespace HTPair.Coeffs
open MeasureTheory Filter
open scoped ENNReal NNReal Classical

variable {d : Shape} {G : Type} [Group G] [Countable G]
  {P : Dynamics d G} {F : Fin d.p → G} {flatG : G → Prop}
  (D : Coeffs P F flatG)

/-- A low-frequency exclusion leaves finite total energy on distinct labels. -/
def TailEnergy (j : G × Fin d.p) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ S : Finset G,
    (∑ a ∈ S, ∫⁻ x, if P.space.first x a ∧ δ ≤ ‖x.2‖ then
      ENNReal.ofReal ((D.Kraw j x a)^2) else 0 ∂P.measure) ≤ B

theorem raw_control (j : G × Fin d.p) (ht : D.TailEnergy j) (ε : ℝ) (he : 0 < ε) :
    ∃ E : Set P.X, MeasurableSet E ∧ P.measure E ≤ ENNReal.ofReal ε ∧
      ∃ w : P.X → ℝ, Integrable w P.measure ∧ ∀ x ∉ E,
        D.OK j x ∧ ∀ A : Finset G, P.space.ValidFin x A →
          (∑ a ∈ A, (D.Kraw j x a)^2) ≤ w x := by
  obtain ⟨δ,hδ,hδ'⟩ := P.small_covectors ε he
  obtain ⟨B,hB,hs⟩ := ht δ hδ
  have heq : ∀ᵐ x ∂P.measure, ∀ a b, P.tie x.1 a b →
      D.Kraw j x a = D.Kraw j x b :=
    ae_all_iff.mpr fun a => ae_all_iff.mpr (D.Kraw_tie j a)
  have hg : MeasurableSet {x : P.X | δ ≤ ‖x.2‖} :=
    measurableSet_le measurable_const measurable_snd.norm
  obtain ⟨w, hw, henv⟩ := V.masked_envelope P.space (D.Kraw j) (D.Kraw_meas j) heq
    (fun x => δ ≤ ‖x.2‖) hg B hB hs
  obtain ⟨N, hN, hmN, hνN⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp (heq.and henv))
  let R := {x : P.X | ‖x.2‖ < δ}
  have hmR : MeasurableSet R := measurableSet_lt measurable_snd.norm measurable_const
  have hsmall : P.measure (R ∪ N) ≤ ENNReal.ofReal ε := by
    refine (measure_union_le R N).trans ?_
    rwa [hνN, add_zero]
  refine ⟨R ∪ N, hmR.union hmN, hsmall, w, hw, ?_⟩
  intro x hx
  have hbig : δ ≤ ‖x.2‖ := le_of_not_gt fun hi => hx (Or.inl hi)
  have hgood := not_not.mp (mt (@hN x) (fun hn => hx (Or.inr hn)))
  have hb := hgood.2 hbig
  obtain ⟨m,hm⟩ := exists_nat_gt (w x)
  exact ⟨⟨hgood.1, m, fun A hA => (hb A hA).trans hm.le⟩, hb⟩

theorem good_ae (j : G × Fin d.p) (ht : D.TailEnergy j) :
    ∀ᵐ x ∂P.measure, D.OK j x := by
  apply ae_iff.mpr
  refine le_antisymm ?_ (show 0 ≤ _ from zero_le)
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨E, _, hE, _, _, h⟩ := D.raw_control j ht ε (NNReal.coe_pos.mpr hε)
  have hsub : {x | ¬ D.OK j x} ⊆ E := by
    intro x hx
    exact Classical.byContradiction fun hn => hx (h x hn).1
  simpa only [zero_add, ENNReal.ofReal_coe_nnreal] using (measure_mono hsub).trans hE

theorem K_eq_of_energy (j : G × Fin d.p) (ht : D.TailEnergy j) :
    ∀ᵐ x ∂P.measure, ∀ a, D.K j x a = D.Kraw j x a := by
  filter_upwards [D.good_ae j ht] with x hx a
  rw [K, ite_eq_left hx]

theorem rows_of_energy (ht : ∀ j, D.TailEnergy j) :
    HTOrbit.V.Rows P.space D.K where
  meas := D.K_meas
  tied := by
    intro j x a b hab
    by_cases h : D.OK j x
    · simp only [K, ite_eq_left h]
      exact h.1 a b hab
    · simp only [K, ite_eq_right h]
  bound := by
    intro j x
    by_cases h : D.OK j x
    · obtain ⟨n, hn⟩ := h.2
      refine ⟨n, fun A hA => ?_⟩
      simp only [K, ite_eq_left h]
      exact hn A hA
    · exact ⟨0, fun _ _ => by simp [K,h]⟩
  low := by
    intro j ε he
    obtain ⟨E, hm, hs, w, hi, hc⟩ := D.raw_control j (ht j) ε he
    refine ⟨E, hm, hs, w, hi, ?_⟩
    intro x hx A hA
    obtain ⟨ho,hw⟩ := hc x hx
    simp only [K, ite_eq_left ho]
    exact hw A hA

end HTPair.Coeffs

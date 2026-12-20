import FirstOrder.SReserve
import FirstOrder.SBounds
import FirstOrder.LActors

/-! # A common choice of small positive motion parameters -/
noncomputable section
namespace HTFirst.S
open Filter FiniteTransport

theorem small_positive (I : Type) [Countable I] (b : ℝ) (hb : 0 < b) :
    ∃ e : I → ℝ, (∀ i, 0 < e i) ∧ (∀ i, e i ≤ b) ∧
      ∀ a : ℝ, 0 < a → ∀ᶠ i in cofinite, e i ≤ a := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat I
  have ht : Tendsto f cofinite atTop := Nat.cofinite_eq_atTop ▸ hf.tendsto_cofinite
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp ht
  refine ⟨fun i => min b (1 / ((f i : ℝ)+1)),fun i => ?_,fun _ => min_le_left _ _,?_⟩
  · exact lt_min hb (by positivity)
  · intro a ha
    exact (h.eventually (gt_mem_nhds ha)).mono fun _ hi => (min_le_right _ _).trans hi.le

theorem clock_exists (n : ℕ) [NeZero n] (I : Type) [Countable I] :
    ∃ δ : ℝ, 0 < δ ∧ Nonempty (Clock n I δ) := by
  obtain ⟨δ,hδ,hg,hl⟩ := Local.actors n
  obtain ⟨b,hb,hclose⟩ := radius_close δ hδ
  obtain ⟨u,hu,hcap,hsmall⟩ := small_positive I (min 1 b) (lt_min zero_lt_one hb)
  refine ⟨δ,hδ,⟨⟨EuclideanSpace.single (0 : Fin n) (1 : ℝ),by simp,u,hu,
    fun i => (hcap i).trans (min_le_left _ _),?_,hl⟩⟩⟩
  intro h hh
  apply hg (fun i => radius (u i) h) (fun i => radius_pos _ _)
  · exact fun i => hclose _ (hu i).le ((hcap i).trans (min_le_right _ _)) _ hh
  · intro ε hε
    obtain ⟨c,hc,he⟩ := radius_close ε hε
    exact (hsmall c hc).mono fun i hi => he _ (hu i).le hi _ hh

#print axioms clock_exists
end HTFirst.S

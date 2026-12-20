import FiniteCritical.SpectralEquation
import FiniteCritical.OverlapAssigned

/-! # From the restricted spectral estimate to nonlinear assignment -/
noncomputable section
namespace Critical

open Equiv Metric MeasureTheory
open Spectral Overlap GridBuild

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [μ.IsAddHaarMeasure]

def Expansion (μ : Measure X) (r : ℕ) : Prop :=
  ∀ L : ℝ, 1 < L → ∃ N : ℕ, 0 < N ∧ ∃ g : Fin N → Perm X,
    Actors g r 4 ∧ ∃ v : ℝ, 0 < v ∧ Cover.Expands μ (fun i => ⇑(g i)) L v

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X] in
theorem ordered_actors {r N : ℕ} {b : ℝ} (hb : b ≤ 1/32)
    (g : Fin N → X ≃ₜ X) (h : ∀ i, Good r b (g i)) :
    Actors (fun i => (g i).toEquiv) r 4 := by
  refine ⟨?_,?_,?_⟩
  · intro i
    refine ⟨?_,(h i).smooth,(h i).inverse⟩
    intro x hx
    rw [mem_closedBall_zero_iff] at hx
    exact (h i).outside x (le_of_not_ge hx)
  · exact fun i => Calculus.size_mono (h i).forward_size le_rfl (by linarith)
  · exact fun i => Calculus.size_mono (h i).inverse_size (Nat.le_succ r) (by linarith)

/-- The second use of the restricted gap. The family size is fixed
after prescribing the expansion factor and before the bad set. -/
theorem expansion_of_chart {G H : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {π : G →* (H →L[ℝ] H)} (A : AffineChart μ π) (h : BISGInput π) (r : ℕ) :
    Expansion μ r := by
  intro L hL
  obtain ⟨b,p,hg,_,_,v,_,_,hb,_,_,_,hv,hex⟩ :=
    A.equations_four_five h r (by norm_num : (0:ℝ)<1/32) hL
  let e := (Fintype.equivFin p.ι).symm
  let g (i : Fin (Fintype.card p.ι)) := (p.actor (e i)).toEquiv
  refine ⟨Fintype.card p.ι, Fintype.card_pos, g,
    ordered_actors hb (fun i => p.actor (e i)) (fun i => hg (e i)),v,hv,?_⟩
  intro S _ hS hμ
  have eq : (⋃ i, g i '' S) = ⋃ i, p.actor i '' S := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨e i,hi⟩
    · rintro ⟨i,hi⟩
      obtain ⟨j,rfl⟩ := e.surjective i
      exact ⟨j,hi⟩
  rw [eq]
  exact hex S hS hμ

variable [Nontrivial X] {r : ℕ}

/-- Uniform transport after the desired reduction in maximum norm is
fixed. The output list and volume threshold precede the choice of input. -/
theorem Expansion.spread (h : Expansion μ r) (hr : 1 ≤ r) {C : ℝ} (hc : 1 ≤ C) :
    ∃ (F : List (Perm X)) (m : ℕ) (q W d : ℝ),
      0 < q ∧ 1 ≤ W ∧ 0 < d ∧ (∀ x ∈ F, Actor 4 x) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ d →
      ∀ E : Set X, IsOpen E → E ⊆ closedBall 0 (5/8) → μ E ≤ ENNReal.ofReal q →
      ∀ H : Perm X, Flat E ((H : X → X) - id) r (C*ε) →
         ∃ Φ : Perm X, Small r 1 (ε/8) Φ ∧ Word.Rep (Small r 1 (W*ε)) F m (H * Φ⁻¹) := by
  obtain ⟨U,hU,choose⟩ := assigned_transport μ hr (zero_le_one.trans hc) 4
  let θ := (1/8) / (1+U)
  have ht : 0 < θ := by unfold θ; positivity
  have hbound : U * θ ≤ 1/8 := by
    unfold θ
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  obtain ⟨L,hL,H⟩ := choose θ ht
  obtain ⟨N,hN,g,hg,v,hv,exp⟩ := h L hL
  let _ : NeZero N := ⟨hN.ne'⟩
  obtain ⟨q,W,d,hq,hW,hd,k⟩ := H N g v hv hg exp
  refine ⟨actorList g,2*N,q,W,d,hq,hW,hd,hg.valid,?_⟩
  intro ε hε e E hE hu hs f hf
  obtain ⟨Φ,hΦ,hw⟩ := k ε hε e E hE hu hs f hf
  exact ⟨Φ,hΦ.mono le_rfl (by linarith only [mul_le_mul_of_nonneg_right hbound hε]),hw⟩

end Critical

import FiniteCritical.AverageWord

/-!
Equation (7) from (4), including a uniform C^r price independent of the
requested integral gain. The Hilbert norm controls all orders using
the same chosen sequence. The last theorem states the unbundled top
derivative estimate needed by the large-field decomposition.
-/

noncomputable section
namespace Critical.Average
open MeasureTheory Equiv Spectral
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure]
    {r : ℕ} {C₀ : ℝ}

/-- A form usable with any finite averaging theorem giving (4).
The two uniform costs are explicit and independent of δ. -/
theorem descent_of_average
    (avg : ∀ b : ℝ, 0 < b → b ≤ 1/32 →
      ∃ (p : Distribution (E ≃ₜ E)) (hg : ∀ i, Good r b (p.actor i))
        (R K : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
          LocalAverage μ p hg R K ∧ ‖R‖ ≤ b ∧ HasFiniteRank K)
    (hr : 1 ≤ r) (hC₀ : 1 ≤ C₀) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (η c : ℝ) (F : List (Perm E)) (m : ℕ),
      0 < η ∧ 0 < c ∧ (∀ j ∈ F, Actor 4 j) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ c → ∀ H : Perm E,
        Small r (3/8) (C₀*ε) H → Small (r-1) (3/8) (η*ε) H →
        ∃ D : Perm E, Word.Rep (Small r 4 (ratioCost r C₀ * ε)) F (2*m) (H * D⁻¹) ∧
          ∃ hd : Small r (1/2) (finalCost r C₀ * ε) D, ‖jet μ (regular hd)‖ ≤ δ * ε := by
  obtain ⟨c,hc,th⟩ := threshold E r hC₀
  obtain ⟨b,m,hb,hbs,hm,arith⟩ := choose_parameters μ r hC₀ hδ
  obtain ⟨p,hg,R,K,hp,hR,hK⟩ := avg b hb hbs
  obtain ⟨η,hη,_,drift⟩ := mean_bound μ hr hb hbs p hg hp hR hK
  refine ⟨η,c,entries p,m,hη,hc,entries_valid p hg,?_⟩
  intro ε he hec H hH hL
  obtain ⟨hinv,hinc,hsize,hdet,hw⟩ := th ε he hec m hm
  have ht : η*ε ≤ η*(C₀*ε) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left he hC₀) hη.le
  obtain ⟨u,Q,h0,hend,hq,hu,hl⟩ := increments hr hH hinv hm (hL.mono le_rfl ht)
  let a := incrementScale r m C₀ ε
  have ha : 0 ≤ a := scale_nonneg _ _ hC₀ he
  have hv (t : ℕ × p.ι) : Small r (1/2) (actorCost r * a) (factor p u t) :=
    conjugate_small (hg t.2) hbs (hu t.1) hinc
  have hmean : ∀ j < m, ‖∑ i, p.w i • jet μ (regular (hv (j,i)))‖ ≤ driftCost μ r * b * a :=
    fun j _ => drift a (u j) (hu j) hinc (hl j)
  have hvn := mul_nonneg (zero_le_one.trans (actorCost_ge r)) ha
  have hmn := mul_nonneg (mul_nonneg (driftCost_nonneg μ r) hb.le) ha
  obtain ⟨xs,hxs,hprod,hD,hjet⟩ := select_list μ p.w p.nonneg p.mass hr hvn hmn
    u Q h0 hq (factor p u) hv hmean hsize hdet
  have hword := write_word p u xs hxs hu hv hm hC₀ he hw
  rw [hprod,hend] at hword
  have heq : (m:ℝ) * growth r * (actorCost r * a) = finalCost r C₀ * ε :=
    scale_prod r hm C₀ ε
  exact ⟨(xs.map (factor p u)).prod, hword, hD.mono le_rfl heq.le, hjet.trans (arith ε he)⟩

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {π : G →* (V →L[ℝ] V)}

/-- Hilbert version of (7), retaining the order of all choices. -/
theorem descentJet (X : AffineChart μ π) (hgap : BISGInput π)
    (hr : 1 ≤ r) (hC₀ : 1 ≤ C₀) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ δ : ℝ, 0 < δ →
      ∃ (η c C : ℝ) (F : List (Perm E)) (m : ℕ),
        0 < η ∧ 0 < c ∧ 1 ≤ C ∧ (∀ j ∈ F, Actor 4 j) ∧
        ∀ ε : ℝ, 0 ≤ ε → ε ≤ c → ∀ H : Perm E,
          Small r (3/8) (C₀*ε) H → Small (r-1) (3/8) (η*ε) H →
          ∃ D : Perm E, Word.Rep (Small r 4 (C*ε)) F m (H * D⁻¹) ∧
            ∃ hd : Small r (1/2) (C₁*ε) D, ‖jet μ (regular hd)‖ ≤ δ * ε := by
  refine ⟨finalCost r C₀, finalCost_ge r hC₀, ?_⟩
  intro δ hδ
  obtain ⟨η,c,F,m,hη,hc,hF,h⟩ := descent_of_average (μ := μ)
    (fun _ hb _ => X.equation_four hgap r hb) hr hC₀ hδ
  exact ⟨η,c,ratioCost r C₀,F,2*m,hη,hc,ratioCost_ge r hC₀,hF,h⟩


/-- Unbundled top derivative estimate for the launch of the concentration step. -/
theorem descent (X : AffineChart μ π) (hgap : BISGInput π)
    (hr : 1 ≤ r) (hC₀ : 1 ≤ C₀) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ δ : ℝ, 0 < δ →
      ∃ (η c C : ℝ) (F : List (Perm E)) (m : ℕ),
        0 < η ∧ 0 < c ∧ 1 ≤ C ∧ (∀ j ∈ F, Actor 4 j) ∧
        ∀ ε : ℝ, 0 ≤ ε → ε ≤ c → ∀ H : Perm E,
          Small r (3/8) (C₀*ε) H → Small (r-1) (3/8) (η*ε) H →
          ∃ D : Perm E, Word.Rep (Small r 4 (C*ε)) F m (H * D⁻¹) ∧
            Small r (1/2) (C₁*ε) D ∧
            (∫ x, ‖iteratedFDeriv ℝ r ((D : E → E)-id) x‖^2 ∂μ) ≤ (δ*ε)^2 := by
  obtain ⟨C₁,h₁,choose⟩ := descentJet X hgap hr hC₀
  refine ⟨C₁,h₁,?_⟩
  intro δ hδ
  obtain ⟨η,c,C,F,m,hη,hc,hC,hF,step⟩ := choose (δ/2) (half_pos hδ)
  refine ⟨η,c,C,F,m,hη,hc,hC,hF,?_⟩
  intro ε he hl H hH hL
  obtain ⟨D,hword,hD,hjet⟩ := step ε he hl H hH hL
  refine ⟨D,hword,hD,?_⟩
  calc
    _ ≤ 4 * ‖jet μ (regular hD)‖^2 := jet_dominates μ (regular hD) le_rfl
    _ ≤ 4 * (δ/2*ε)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hjet 2) (by norm_num)
    _ = _ := by ring

end Critical.Average

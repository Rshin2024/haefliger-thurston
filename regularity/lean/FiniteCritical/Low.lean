import FiniteCritical.LowResidual

/-!
# Low-mode removal, equation (6) of Perfectness.tex

The analytic input is an arbitrary finite-order displacement.  The smooth
actors, word length, factor bound, and smallness threshold are fixed before
the input is chosen.  The top derivative estimate is independent of the
requested gain in the lower derivatives.
-/
noncomputable section
namespace Critical.Low
open MeasureTheory Equiv

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {B η : ℝ}

/-- An ordered product of exactly one bracket for each field. -/
theorem ordered [Fintype J] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [HasContDiffBump E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (S : Fields J E)
    (r : ℕ) (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ (F : J → Perm E) (C c : ℝ), 1 ≤ C ∧ 0 < c ∧ (∀ j, Actor 1 (F j)) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ c → ∀ Y : Perm E, Small (r+1) (1/4) (B*ε) Y →
        ∃ (L : J → Perm E) (H : Perm E),
          Y = Word.word (order J) F L * H ∧
          (∀ j, Small (r+1) (9/32) (C*ε) (L j)) ∧
          Small (r+1) (3/8) (top (r+1) B*ε) H ∧ Small r (3/8) (η*ε) H := by
  obtain ⟨c₀,hc₀,ht⟩ := threshold r B hη
  obtain ⟨F,C,c,hC,hc,hf,h⟩ := approximate_input μ S r hB
    (by positivity : 0 < η/2)
  refine ⟨F,C,min c₀ c,hC,lt_min hc₀ hc,hf,?_⟩
  intro ε he e Y hy
  have th := ht ε he (le_min_iff.mp e).1
  obtain ⟨L,hl,hw,err⟩ := h ε he (le_min_iff.mp e).2 Y hy
  exact ⟨L,(Word.word (order J) F L)⁻¹*Y,(mul_inv_cancel_left _ _).symm,
    hl,residual_top th hy hw,residual_lower th hy hw err⟩

theorem rep [Fintype J] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [HasContDiffBump E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (S : Fields J E)
    (hr : 1 ≤ r) (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ (F : List (Perm E)) (C c : ℝ), 1 ≤ C ∧ 0 < c ∧ F.length = Fintype.card J ∧
      (∀ j ∈ F, Actor 1 j) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ c → ∀ Y : Perm E, Small r (1/4) (B*ε) Y →
        ∃ W H : Perm E, Y = W*H ∧ Word.Rep (Small r 1 (C*ε)) F (Fintype.card J) W ∧
          Small r (3/8) (top r B*ε) H ∧ Small (r-1) (3/8) (η*ε) H := by
  cases r with
  | zero => omega
  | succ n =>
    obtain ⟨A,C,c,hC,hc,hA,q⟩ := ordered μ S n hB hη
    refine ⟨(order J).map A,C,c,hC,hc,by rw [List.length_map,order_length],?_,?_⟩
    · intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact hA i
    · intro ε he e Y hy
      obtain ⟨L,H,hY,hl,s,t⟩ := q ε he e Y hy
      have w := Word.word_rep (order J) A L (Small (n+1) 1 (C*ε))
        (fun i _ => (hl i).mono (by norm_num) le_rfl)
      rw [order_length] at w
      exact ⟨_,H,hY,w,s,t⟩

/-- Equation (6) with the explicit cost 'top r B'.  The list contains n+1 fixed actors. -/
theorem remove (I : Type) [Fintype I] [Nonempty I]
    (hr : 1 ≤ r) (hB : 0 ≤ B) (hη : 0 < η) :
    ∃ (F : List (Perm (EuclideanSpace ℝ I))) (C c : ℝ),
      1 ≤ C ∧ 0 < c ∧ F.length = Fintype.card I + 1 ∧
      (∀ j ∈ F, Actor 1 j) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ c → ∀ Y : Perm (EuclideanSpace ℝ I),
        Small r (1/4) (B*ε) Y →
        ∃ W H : Perm (EuclideanSpace ℝ I), Y = W*H ∧
          Word.Rep (Small r 1 (C*ε)) F (Fintype.card I + 1) W ∧
          Small r (3/8) (top r B*ε) H ∧ Small (r-1) (3/8) (η*ε) H := by
  classical
  simpa only [Fintype.card_option] using
    rep (volume : Measure (EuclideanSpace ℝ I)) (euler I) hr hB hη

/-- The order of choices in (6), with the uniform top-order constant quantified
before the requested accuracy. -/
theorem removal (I : Type) [Fintype I] [Nonempty I]
    (hr : 1 ≤ r) (hB : 0 ≤ B) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ η : ℝ, 0 < η →
    ∃ (F : List (Perm (EuclideanSpace ℝ I))) (C c : ℝ),
      1 ≤ C ∧ 0 < c ∧ F.length = Fintype.card I + 1 ∧
      (∀ j ∈ F, Actor 1 j) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ c → ∀ Y : Perm (EuclideanSpace ℝ I),
        Small r (1/4) (B*ε) Y →
        ∃ W H : Perm (EuclideanSpace ℝ I), Y = W*H ∧
          Word.Rep (Small r 1 (C*ε)) F (Fintype.card I + 1) W ∧
          Small r (3/8) (C₀*ε) H ∧ Small (r-1) (3/8) (η*ε) H :=
  ⟨top r B,top_ge _ hB,fun _ hη => remove I hr hB hη⟩

end Critical.Low

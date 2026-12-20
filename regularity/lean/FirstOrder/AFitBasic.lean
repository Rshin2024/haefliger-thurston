import FirstOrder.APlace

/-! Monotonicity of chart costs and the zero-cost idle transport. -/

noncomputable section
namespace HTFirst.A
open FiniteTransport

variable {n k : ℕ}

lemma bound_nonneg {ε : ℝ} {x : Row n k} (h : Bound x ε) : 0 ≤ ε := by
  let o : Δ k := stdSimplex.vertex 0
  exact (norm_nonneg _).trans (h o o 0)

lemma Extends.mono {P Q : ℝ} {x : Row n k} {F : Joint n k → E n}
    (h : Extends P x F) (hpq : P ≤ Q) : Extends Q x F :=
  ⟨h.smooth, h.value, fun z hz => h.off z (hpq.trans_lt hz),
    fun z => (h.bound z).trans hpq, fun z => (h.deriv z).trans hpq, h.spatial⟩

lemma Fit.mono {P Q : ℝ} {x : Row n k} (h : Fit P x) (hpq : P ≤ Q) : Fit Q x := by
  intro m hm u
  obtain ⟨F,hF⟩ := h m hm u
  exact ⟨F,hF.mono hpq⟩

lemma fit_idle (n k : ℕ) {P : ℝ} (h : 0 ≤ P) : Fit P (idle n k) := by
  intro m _ u
  refine ⟨fun _ => 0, contDiff_const, ?_, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro a b y
    exact (sub_self y).symm
  · intro z
    simpa only [norm_zero] using h
  · intro z
    simpa using h
  · intro ε hε z v
    simpa using
      mul_nonneg (bound_nonneg hε) (norm_nonneg v)

end HTFirst.A

import PrefixEmbedding
/-!
# Sharp, span-preserving approximation of actual transported vector fields

The selected multiplier is real and even, equals one on the Euclidean
frequency ball T and vanishes outside 2T. The bounds here apply in
arbitrary finite dimension. No Sobolev estimate on the inverse enters.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Phase.Lift
open MeasureTheory Smooth Evaluation
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L T A M : ℝ} {v : Spectrum ι}
  {s d : ℕ} (Y : Lift (standard ι))

def moved (x : Space ι) := Y.h x - x
def approx (ht : 1 ≤ T) (v : Spectrum ι) (i : ι) :=
  (Blend.cutoff ι (zero_le_one.trans ht)).truncate (Y.push v i)

omit [DecidableEq ι] in
lemma moved_per : Periodic (standard ι) Y.moved := by
  intro a x;rw [moved,Y.deck,add_sub_add_left_eq_sub,moved]

omit [DecidableEq ι] in
lemma moved_smooth : ContDiff ℝ ∞ Y.moved := Y.smooth.sub contDiff_id

lemma push_low (ha : 1 ≤ A) (h₁ : ∀ x, ‖fderiv ℝ Y.h x‖ ≤ A)
    (hM : ∀ i x, ‖v i x‖ ≤ M) (i : ι) (x : Space ι) :
    ‖Y.push v i x‖ ≤ Fintype.card ι * (A*M) := by
  have h (j : ι) : ‖Y.component v i j x‖ ≤ A*M := by
    rw [component,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (Y.J_low i j h₁ _) (hM j _) (norm_nonneg _) (zero_le_one.trans ha)
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ _ (fun j _ => h j)).trans
  rw [Finset.card_univ,nsmul_eq_mul]

lemma push_real (h : ∀ i x, conj (v i x) = v i x) (i : ι) (x : Space ι) :
    conj (Y.push v i x) = Y.push v i x := by
  rw [push,map_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [component,Complex.real_smul,map_mul,Complex.conj_ofReal,h]

lemma approx_order (ht : 1 ≤ T) (ha : 1 ≤ A)
    (h₁ : ∀ x, ‖fderiv ℝ Y.h x‖ ≤ A) (hv : ∀ i, Trig L (v i))
    (hM : ∀ i x, ‖v i x‖ ≤ M) (i : ι) (x : Space ι) (r : ℕ) :
    ‖iteratedFDeriv ℝ r (Y.approx ht v i) x‖ ≤
      (Fintype.card ι * Blend.cost ι r) * A * T^r * M := by
  apply (Blend.sharp ht (Y.push_cont hv i) (Y.push_low ha h₁ hM i) x r).trans
  exact le_of_eq (by ring)

def sobPrice (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) :=
  price ι d * 2 * 6^Fintype.card ι * (1+Fintype.card ι*embeddingCost ι (d+1))

lemma sobPrice_nn (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) : 0 ≤ sobPrice ι d := by
  have h := price_nn ι d
  have e := embedding_nn ι (d+1)
  unfold sobPrice;positivity

theorem transport_sobolev (hl : 1 ≤ L) (ha : 1 ≤ A) (hm : 0 ≤ M)
    (h₁ : ∀ x, ‖fderiv ℝ Y.h x‖ ≤ A)
    (h₂ : ∀ x, ‖fderiv ℝ Y.h.symm x‖ ≤ A)
    (hd : s+Fintype.card ι < d)
    (hv : ∀ i, Trig L (v i)) (hM : ∀ i x, ‖v i x‖ ≤ M)
    (P : Cutoff ι T) (hsep : 2*A*L ≤ T)
    (i : ι) (x : Space ι) (r : ℕ) (hr : r ≤ s) :
    ‖iteratedFDeriv ℝ r (Y.push v i - P.truncate (Y.push v i)) x‖ ≤
      sobPrice ι d * A^(7*d+Fintype.card ι+1) * L^Fintype.card ι *
        T⁻¹^(d-s-Fintype.card ι) * (1+Hnorm (d+Fintype.card ι+3) Y.moved) * M := by
  let H := Hnorm (d+Fintype.card ι+3) Y.moved
  let C := Fintype.card ι * embeddingCost ι (d+1)
  have hn : 0 ≤ H := Hnorm_nn _ _
  have hc : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (embedding_nn _ _)
  have hp := price_nn ι d
  have ht : 0 ≤ T := (by positivity : 0 ≤ 2*A*L).trans hsep
  have e : Frechet (d+1) (C*H) Y.moved :=
    embedding_vector Y.moved_smooth Y.moved_per (by omega)
  apply (Y.transport hl ha (mul_nonneg hc hn) hm h₁ h₂ hd e hv hM P hsep i x r hr).trans
  have h : 1+C*H ≤ (1+C)*(1+H) := by nlinarith
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (by positivity : 0 ≤ price ι d * 2 * 6^Fintype.card ι * A^(7*d+Fintype.card ι+1) *
      L^Fintype.card ι * T⁻¹^(d-s-Fintype.card ι))) hm).trans
  unfold sobPrice C H
  exact le_of_eq (by ring)

/-- Both norm estimates, finite bandwidth, the span assertion and the
reality assertion for the very same output, in all orders. -/
theorem approximation (hl : 1 ≤ L) (ha : 1 ≤ A) (hm : 0 ≤ M)
    (h₁ : ∀ x, ‖fderiv ℝ Y.h x‖ ≤ A)
    (h₂ : ∀ x, ‖fderiv ℝ Y.h.symm x‖ ≤ A)
    (hv : ∀ i, Trig L (v i)) (hM : ∀ i x, ‖v i x‖ ≤ M) (hsep : 2*A*L ≤ T) :
    ∃ w : Spectrum ι,
      (∀ i, Trig (2*T) (w i)) ∧
      ((∀ i x, conj (v i x) = v i x) → ∀ i x, conj (w i x) = w i x) ∧
      (∀ E F, (∀ i, InSpan E (v i)) → (∀ i, InSpan F (Y.displacement i)) →
        ∀ i, InSpan (F ⊔ E) (w i)) ∧
      (∀ i x r, ‖iteratedFDeriv ℝ r (w i) x‖ ≤
        (Fintype.card ι * Blend.cost ι r) * A * T^r * M) ∧
      (∀ s d : ℕ, s+Fintype.card ι < d → ∀ i x r, r ≤ s →
        ‖iteratedFDeriv ℝ r (Y.push v i - w i) x‖ ≤
          sobPrice ι d * A^(7*d+Fintype.card ι+1) * L^Fintype.card ι *
            T⁻¹^(d-s-Fintype.card ι) * (1+Hnorm (d+Fintype.card ι+3) Y.moved) * M) := by
  have ht : 1 ≤ T := (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) ha) hl).trans hsep
  exact ⟨Y.approx ht v,
    fun i => Blend.finite _ _,
    fun h i => Blend.real _ (Y.push_real h i),
    fun _ _ he hf => Y.transport_span hv hf he _,
    Y.approx_order ht ha h₁ hv hM,
    fun _ _ hd => Y.transport_sobolev hl ha hm h₁ h₂ hd hv hM _ hsep⟩

end HaefligerThurston.Prefix.Phase.Lift

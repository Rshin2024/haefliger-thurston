import FourierPassSend
/-!
# A common finite list of old factors acts on simultaneous pairs
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Pass
open Smooth Prefix Prefix.Phase Prefix.Torus AffinePlot.Sheets Real Filter
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι] {q p n i j k l s m P Q L d r r₀ : ℕ}
  {b : Phase.Frame ι} {T t H A B C ε δ : ℝ} {g h : Lifts ι}
  {f : Torus.Field ι} {M K : ℕ→ℝ}

variable [DecidableEq ι] {a b c d : Actual ι} {p₀ p₁ p₂ u : ℕ}


lemma Row.send_pair (w : Row ι t p₀ u r₀ M a b) (ht : 0<t) (hu : t≤1/4)
    (hc : ∀ r, M r≤K r) (hr : 1≤r₀)
    (x : (c,d) ∈ pairs (cloud ι l (t^p₁) r₀ K) (t^p₂))
    (e₁ : order k P≤u) (f₁ : order k P≤l)
    (e₂ : order k Q≤u) (f₂ : order k Q≤l)
    (h₀ : P+2≤p₀) (h₁ : P+2≤p₁) (hp : 1≤P)
    (hq : Q+2≤p₂)
    (tax : t*fee k P (overhead ι (order k P)) ≤ 1)
    (cost : t*fee k Q (2*overhead ι (order k Q)) ≤ 1) :
    (a*c*b⁻¹,a*d*b⁻¹) ∈ precise (cloud ι k (t^P) r₀ (shift ι K)) k (t^Q) := by
  obtain ⟨v,g⟩ := w.send ht hu hc hr x.1 e₁ f₁ h₀ h₁ hp tax
  obtain ⟨u,h⟩ := w.send ht hu hc hr x.2.1 e₁ f₁ h₀ h₁ hp tax
  refine ⟨v,u,?_⟩
  dsimp only
  rw [g,h]
  have hf := order_ge k Q
  apply difference _ ht (simple hu) cost (w.low ht hu x.1 e₂ f₂ (by omega))
    (w.low ht hu x.2.1 e₂ f₂ (by omega))
  have hq' := x.2.2.mono (pow_le_pow_of_le_one ht.le (simple hu) hq)
  exact (move_pair w.chart.1 hq' _).mono
    (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg ht.le _))

def Good (t : ℝ) (p₀ u r₀ : ℕ) (M : ℕ→ℝ) (v : List (Actual ι)) :=
  ∀ a∈v, ∀ b∈v, Row ι t p₀ u r₀ M a b

structure Send (ι : Type) [Fintype ι] (t : ℝ) (p₀ u r₀ : ℕ) (M : ℕ→ℝ)
    (U V : Set (Actual ι)) (B A : Set (Actual ι × Actual ι)) : Prop where
  single : ∀ v : List (Actual ι), Good t p₀ u r₀ M v → Prelim.sends v U V
  pair : ∀ v : List (Actual ι), Good t p₀ u r₀ M v → Prelim.sendsPair v B A

end HaefligerThurston.Fourier.Tower.Pass

import HigherRealTorusScale

/-! Uniform high-order envelopes. The cost of composition and inversion
is linear in the incoming high envelope and never depends on a higher
order of that envelope. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Filter Scene Fourier.Tower

variable {Ω : Type} [Scene Ω]

def charge (C : ℕ) (K : ℕ → ℝ) (x : Ω) (r : ℕ) :=
  Pass.high K C (σ x) (env x).M r

lemma charge_nn (C : ℕ) {K : ℕ → ℝ} (hK : ∀ i, 1 ≤ K i) (x : Ω) (r : ℕ) :
    0 ≤ charge C K x r := by
  have ht := positive x
  have h := hK r
  have hm := (env x).Mn r
  unfold charge Pass.high;positivity

lemma charge_mono {C D : ℕ} {K H : ℕ → ℝ} (e : C ≤ D) (hK : ∀ i, 0 ≤ K i)
    (f : ∀ i, K i ≤ H i) (x : Ω) (r : ℕ) :
    charge C K x r ≤ charge D H x r := by
  have ht := positive x
  apply mul_le_mul_of_nonneg_right _ (zero_le_one.trans ((env x).Mn r))
  have h := hK r
  exact mul_le_mul (f r) (one_div_le_one_div_of_le (pow_pos ht D)
    (pow_le_pow_of_le_one ht.le (unit x) e) |>.trans_eq' (by rw [one_div]) |>.trans_eq (by rw [one_div]))
    (by positivity) (h.trans (f r))

def Expense (f : Ω → ℕ → ℝ) :=
  ∃ C : ℕ, ∃ K : ℕ → ℝ, (∀ r, 1 ≤ K r) ∧
    ∀ᶠ x in stage, ∀ r, (env x).r₀ ≤ r → f x r ≤ charge C K x r

namespace Expense
variable {f g u : Ω → ℕ → ℝ}

lemma free (h : ∀ᶠ x in stage, ∀ r, (env x).r₀ ≤ r → f x r ≤ (env x).M r) : Expense f := by
  refine ⟨0,fun _ => 1,fun _ => le_rfl,?_⟩
  simpa [charge,Pass.high] using h

lemma accepted (h : Expense f) :
    ∀ᶠ x in stage, ∀ r, (env x).r₀ ≤ r →
      f x r ≤ Pass.high (env x).K (env x).C (σ x) (env x).M r := by
  obtain ⟨C,K,hK,e⟩ := h
  filter_upwards [e,meet (Ω:=Ω) {C:=C,K:=K}] with x h₁ h₂
  exact fun r hr => (h₁ _ hr).trans (charge_mono h₂.C (fun i => zero_le_one.trans (hK i))
    h₂.K x r)

lemma common (h : Expense f) (k : Expense g) :
    ∃ C K, (∀ r, 1 ≤ K r) ∧ ∀ᶠ x in stage, ∀ r, (env x).r₀ ≤ r →
      f x r ≤ charge C K x r ∧ g x r ≤ charge C K x r := by
  obtain ⟨c,V,hV,a⟩ := h
  obtain ⟨d,W,hW,b⟩ := k
  refine ⟨max c d,fun i => max (V i) (W i),fun i => (hV i).trans (le_max_left _ _),?_⟩
  filter_upwards [a,b] with x i j
  intro r hr
  exact ⟨(i r hr).trans (charge_mono (le_max_left _ _) (fun i => zero_le_one.trans (hV i))
    (fun _ => le_max_left _ _) _ _),
    (j r hr).trans (charge_mono (le_max_right _ _) (fun i => zero_le_one.trans (hW i))
    (fun _ => le_max_right _ _) _ _)⟩

lemma priced {C D : ℕ} {K : ℕ → ℝ} (hK : ∀ i, 1 ≤ K i)
    (A : ℕ → ℝ) (hA : ∀ i, 0 ≤ A i)
    (h : ∀ᶠ x in stage, ∀ r, (env x).r₀ ≤ r →
      f x r ≤ A r * (σ x ^ D)⁻¹ * charge C K x r) : Expense f := by
  refine ⟨D+C,fun r => max 1 (A r*K r),fun _ => le_max_left _ _,?_⟩
  filter_upwards [h] with x hx
  intro r hr
  refine (hx r hr).trans ?_
  have he : A r * (σ x ^ D)⁻¹ * charge C K x r = charge (D+C) (fun i => A i*K i) x r := by
    unfold charge Pass.high
    rw [pow_add,mul_inv];ring
  rw [he]
  exact charge_mono le_rfl (fun i => mul_nonneg (hA i) (zero_le_one.trans (hK i)))
    (fun _ => le_max_right _ _) _ _

lemma scale (h : Expense f) (D : ℕ) (A : ℕ → ℝ) (hA : ∀ r, 0 ≤ A r)
    (e : ∀ᶠ x in stage, ∀ r, (env x).r₀ ≤ r →
      g x r ≤ A r * (σ x ^ D)⁻¹ * f x r) : Expense g := by
  obtain ⟨C,K,hK,hf⟩ := h
  apply priced (C:=C) (D:=D) hK A hA
  filter_upwards [e,hf] with x he hx
  intro r hr
  have ht := positive x
  exact (he r hr).trans (mul_le_mul_of_nonneg_left (hx r hr)
    (mul_nonneg (hA r) (by positivity)))

end Expense
end HaefligerThurston.TorusCalc

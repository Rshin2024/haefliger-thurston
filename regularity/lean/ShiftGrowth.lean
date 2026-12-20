import ShiftProductBounds
import RapidLinear
import RapidLayout

/-!
# Transport of logarithmically controlled chart families

The input point may depend on the slot. We keep the full jet, including
the value, and use compact sets for the two fixed outside maps.
-/

noncomputable section
namespace HaefligerThurston.Shifts.Product
open Set Metric
open HaefligerThurston.Rapid HaefligerThurston.Slots
open scoped ContDiff

def weight (i : Index) := Real.log (↑(i.1+i.2) + (1:ℝ))

lemma weight_nn (i : Index) : 0 ≤ weight i :=
  Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))

variable {P X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {D : Set P} {x : Index → P → X} {f : Index → X → Y} {g : Index → Y → Z}

def Along (D : Set P) (x : Index → P → X) (f : Index → X → Y) : Prop :=
  ∀ n, ∃ c : Index → ℝ, Moderate weight c ∧
    ∀ i p, p ∈ D → At (f i) n (x i p) (c i)

lemma Along.fixed {F : X → Y} (hF : ContDiff ℝ ∞ F) {K : Set X}
    (hK : IsCompact K) (hx : ∀ i p, p ∈ D → x i p ∈ K) :
    Along D x (fun _ => F) := by
  intro n
  have h (k : ℕ) : ∃ A : ℝ, ∀ y ∈ K, ‖iteratedFDeriv ℝ k F y‖ ≤ A :=
    hK.exists_bound_of_continuousOn (hF.continuous_iteratedFDeriv (by simp)).continuousOn
  choose c hc using h
  obtain ⟨B,hB⟩ := Finite.exists_le (fun j : Fin (n+1) => c j)
  refine ⟨_,Moderate.const weight (le_max_left (0:ℝ) B),?_⟩
  intro i p hp k hk
  exact (hc k _ (hx i p hp)).trans ((hB ⟨k,by omega⟩).trans (le_max_right _ _))

lemma Along.comp (a : Along D x f) (b : Along D (fun i p => f i (x i p)) g)
    (hf : ∀ i, ContDiff ℝ ∞ (f i)) (hg : ∀ i, ContDiff ℝ ∞ (g i)) :
    Along D x (fun i => g i ∘ f i) := by
  intro n
  obtain ⟨c,hc,ha⟩ := a n
  obtain ⟨d,hd,hb⟩ := b n
  have h := ((Moderate.const weight (Nat.cast_nonneg (α:=ℝ) n.factorial)).mul hd).mul
    ((hc.add_one weight_nn).pow n)
  refine ⟨_,h,?_⟩
  intro i p hp k hk
  have hc' := hc.1 i
  have hd' := hd.1 i
  have h₁ : 1 ≤ c i + 1 := le_add_of_nonneg_left hc'
  have h₂ (j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k) :
      ‖iteratedFDeriv ℝ j (f i) (x i p)‖ ≤ (c i + 1)^j :=
    (ha i p hp j (hjk.trans hk)).trans ((le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ h₁ (by omega : j ≠ 0)))
  apply (norm_iteratedFDeriv_comp_le (n:=k) (hg i) (hf i) (by simp) (x i p)
    ((hb i p hp).mono hk le_rfl) h₂).trans
  change _ ≤ n.factorial * d i * (c i + 1)^n
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hk)) hd')
    (pow_le_pow_right₀ h₁ hk) (by positivity) (by positivity)

theorem controlled_along {D : Set X} {g : Index → Diff X}
    (hf : Along D (fun _ p => p) (fun i => act (g i)))
    (hi : Along D (fun i p => act (g i) p) (fun i => act (g i)⁻¹)) :
    Controlled weight D g := by
  intro n
  obtain ⟨a,ha,hu⟩ := hf (n+1)
  obtain ⟨b,hb,hv⟩ := hi (n+1)
  exact ⟨a,b,ha,hb,fun i p hp => (hu i p hp).next,fun i p hp => (hv i p hp).next⟩

end HaefligerThurston.Shifts.Product

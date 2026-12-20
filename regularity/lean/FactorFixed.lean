import FactorIteration
import FactorSchauder
import FactorJets

/-!
# The smooth fixed point with all simultaneous quantitative bounds

An invariant bound is chosen recursively at each order. Eligible orders
get their own a priori bound, without any condition on the set of eligible
orders. The remaining bounds use the preceding one. Compactness comes from
the jet model and a continuous embedding estimate for each derivative.
-/

noncomputable section
namespace HaefligerThurston.Factor
open Set

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
  {a : Scale} {p : ℕ → Seminorm ℝ E} {T : E → E}

def box (p : ℕ → Seminorm ℝ E) (M : ℕ → ℝ) : Set E :=
  {h | ∀ i, p i h ≤ M i}

lemma box_convex (M : ℕ → ℝ) : Convex ℝ (box p M) := by
  have he : box p M = ⋂ i, (p i).closedBall 0 (M i) := by
    ext h
    simp [box]
  rw [he]
  exact convex_iInter fun i => (p i).convex_closedBall _ _

lemma box_nonempty {M : ℕ → ℝ} (hM : ∀ i, 0 ≤ M i) : (box p M).Nonempty :=
  ⟨0, fun i => by rw [map_zero]; exact hM i⟩

lemma box_closed [TopologicalSpace E] (hp : ∀ i, Continuous (p i)) (M : ℕ → ℝ) :
    IsClosed (box p M) := by
  simp only [box, Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (hp i) continuous_const

namespace Bounds
variable (b : Bounds a p T)

def budget (i : ℕ) := b.K i * b.Y i / a.δ

lemma budget_nn (i : ℕ) : 0 ≤ b.budget i :=
  div_nonneg (mul_nonneg (b.K0 i) (b.Y0 i)) a.hd.le

lemma apply_budget {i : ℕ} (hi : b.eligible i)
    {h : E} (hh : p 0 h ≤ b.β) (hp : p i h ≤ b.budget i) :
    p i (T h) ≤ b.budget i := by
  have h1 := mul_le_mul_of_nonneg_left hp (show 0 ≤ 1-2*a.δ by linarith [a.hd'])
  have h2 : b.budget i * a.δ = b.K i * b.Y i := div_mul_cancel₀ _ a.hd.ne'
  linarith only [b.quantitative i hi h hh, h1, h2, mul_nonneg (b.K0 i) (b.Y0 i)]

theorem invariant (h0 : b.eligible 0) (hb : b.budget 0 ≤ b.β) :
    ∃ M : ℕ → ℝ, (∀ i, 0 ≤ M i) ∧ (∀ i, b.eligible i → M i = b.budget i) ∧
      M 0 ≤ b.β ∧ MapsTo T (box p M) (box p M) := by
  classical
  choose A hA hstep using fun i (m : ℝ) => b.qualitative i (max m 0) (le_max_right ..)
  let M : ℕ → ℝ := Nat.rec (motive := fun _ => ℝ) (b.budget 0)
    (fun i m => if b.eligible (i+1) then b.budget (i+1) else A i m / a.δ)
  have hsucc (i : ℕ) : M (i+1) =
      if b.eligible (i+1) then b.budget (i+1) else A i (M i) / a.δ := rfl
  have hnn (i : ℕ) : 0 ≤ M i := by
    cases i with
    | zero => exact b.budget_nn 0
    | succ i =>
      rw [hsucc]; split
      · exact b.budget_nn _
      · exact div_nonneg (hA i (M i)) a.hd.le
  have he (i : ℕ) (hi : b.eligible i) : M i = b.budget i := by
    cases i with
    | zero => rfl
    | succ i => rw [hsucc, ite_eq_left hi]
  refine ⟨M, hnn, he, hb, ?_⟩
  intro h hh i
  have hl : p 0 h ≤ b.β := (hh 0).trans hb
  by_cases hi : b.eligible i
  · rw [he i hi]
    exact b.apply_budget hi hl ((hh i).trans (he i hi).le)
  cases i with
  | zero => contradiction
  | succ i =>
    have hs := hstep i (M i) h hl ((hh i).trans (le_max_left ..))
    have hp := mul_le_mul_of_nonneg_left (hh (i+1)) (sub_nonneg.mpr a.δ_one)
    have he' : M (i+1) * a.δ = A i (M i) := by
      rw [hsucc, ite_eq_right hi, div_mul_cancel₀ _ a.hd.ne']
    linarith only [hs, hp, he']

/-- The general locally convex version takes compactness of every closed
all-order box. The next theorem proves this condition for smooth jets. -/
theorem fixed_point [TopologicalSpace E] [T2Space E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    (h0 : b.eligible 0) (hb : b.budget 0 ≤ b.β)
    (hc : ∀ M, IsCompact (box p M))
    (ht : ContinuousOn T {h | p 0 h ≤ b.β}) :
    ∃ h, T h = h ∧ p 0 h ≤ b.β ∧ ∀ i, b.eligible i → p i h ≤ b.budget i := by
  obtain ⟨M, hM, he, hl, hm⟩ := b.invariant h0 hb
  obtain ⟨h, hh, hf⟩ := schauder (box_nonempty hM) (hc M) (box_convex M)
    (ht.mono (fun _ hx => (hx 0).trans hl)) hm
  exact ⟨h, hf, (hh 0).trans hl, fun i hi => (hh i).trans (he i hi).le⟩

end Bounds

namespace Jets
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {V : ℕ → Type*} [∀ k, NormedAddCommGroup (V k)] [∀ k, NormedSpace ℝ (V k)]
  [∀ k, FiniteDimensional ℝ (V k)]
  {D : ∀ k, V (k+1) →L[ℝ] X →L[ℝ] V k} {B : Set X}
  {q : ℕ → Seminorm ℝ (sections D B)} {F : sections D B → sections D B}

/-- A Sobolev embedding at an arbitrary higher order for each k suffices.
The constants and the required orders need not be uniform. -/
theorem compact_box (hq : ∀ i, Continuous (q i))
    (hemb : ∀ k, ∃ (i : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (h : sections D B) x, ‖h.val k x‖ ≤ C * q i h)
    (M : ℕ → ℝ) : IsCompact (box q M) := by
  apply compact_sections (box_closed hq M)
  intro k
  obtain ⟨i, C, hc, h⟩ := hemb k
  refine ⟨(C * M i).toNNReal, ?_⟩
  intro g hg x
  exact (h g x).trans ((mul_le_mul_of_nonneg_left (hg i) hc).trans (Real.le_coe_toNNReal _))

open scoped ContDiff

theorem smooth_fixed_point (b : Bounds a q F) (h0 : b.eligible 0) (hb : b.budget 0 ≤ b.β)
    (hq : ∀ i, Continuous (q i))
    (hemb : ∀ k, ∃ (i : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (h : sections D B) x, ‖h.val k x‖ ≤ C * q i h)
    (ht : ContinuousOn F {h | q 0 h ≤ b.β}) :
    ∃ h : sections D B, F h = h ∧ ContDiff ℝ ∞ (h.val 0) ∧
      (∀ x, x ∉ B → h.val 0 x = 0) ∧ q 0 h ≤ b.β ∧
      ∀ i, b.eligible i → q i h ≤ b.K i * b.Y i / a.δ := by
  obtain ⟨h, hf, hs, hq'⟩ := b.fixed_point h0 hb (compact_box hq hemb) ht
  exact ⟨h, hf, smooth h 0, supported h 0, hs, hq'⟩

end Jets
end HaefligerThurston.Factor

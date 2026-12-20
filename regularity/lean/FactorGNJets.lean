import FactorGN
import FactorOrders

/-!
# Gagliardo–Nirenberg interpolation on Euclidean jets

The input bound for every terminal directional derivative follows
from the exact ordered tensor norm. The output exponent is 2m/j.
Taking k=2 and m=r−3 yields the orders used in the tame estimate.
-/

noncomputable section
namespace HaefligerThurston.Factor.Jets
open MeasureTheory Set Kernel GN
open scoped ContDiff

variable {I X : Type*}

lemma list_directions (e : I → X) (t : List I) {j : ℕ} (hj : t.length = j) :
    ∃ u : Fin j → I, dirs e j u = t.map e := by
  induction t using List.reverseRecOn generalizing j with
  | nil =>
    subst j
    exact ⟨Fin.elim0,rfl⟩
  | append_singleton t i ih =>
    obtain ⟨u,hu⟩ := ih rfl
    rw [List.length_append,List.length_singleton] at hj
    subst j
    refine ⟨Fin.cons (α := fun _ => I) i u, ?_⟩
    rw [dirs,Fin.tail_cons, Fin.cons_zero, hu, List.map_append, List.map_singleton]

variable [Fintype I] [NormedAddCommGroup X] [NormedSpace ℝ X]
  {V : ℕ → Type*} [∀ k, NormedAddCommGroup (V k)] [∀ k, InnerProductSpace ℝ (V k)]
  {D : ∀ k, V (k+1) →L[ℝ] X →L[ℝ] V k} {B : Set X} {e : I → X}

lemma one_direction (he : Ordered D e) (h : sections D B) (k : ℕ)
    (t : List I) (x : X) :
    ‖derivatives (t.map e) (h.val k) x‖ ≤ ‖h.val (k+t.length) x‖ := by
  obtain ⟨u,hu⟩ := list_directions e t rfl
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← ordered_sum he h k t.length x, ← hu]
  exact Finset.single_le_sum (f := fun u => ‖derivatives (dirs e t.length u) (h.val k) x‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ _)

variable [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [μ.IsAddHaarMeasure]

omit [FiniteDimensional ℝ X] in
lemma projected_terminal (he : Ordered D e) (hB : IsCompact B) (h : sections D B)
    (k : ℕ) (L : V k →L[ℝ] ℝ) (hl : ‖L‖ ≤ 1) (t : List I) :
    moment μ 2 (derivatives (t.map e) (L ∘ h.val k)) ≤
      (homogeneous μ hB (k+t.length) h)^2 := by
  rw [homogeneous_sq,linear_derivatives L (smooth h k)]
  have hc : Continuous (fun x => ‖h.val (k+t.length) x‖^2) := by fun_prop
  have hi : Integrable (fun x => ‖h.val (k+t.length) x‖^2) μ :=
    hc.integrable_of_hasCompactSupport
      ((compact_component hB h _).comp_left (g := fun y => ‖y‖^2) (by simp))
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ =>
    Real.rpow_nonneg (abs_nonneg _) _) hi
  apply Filter.Eventually.of_forall
  intro x
  dsimp only [Function.comp_apply]
  rw [Real.rpow_two,← Real.norm_eq_abs]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (L.le_of_opNorm_le_of_le hl (one_direction he h k t x)).trans_eq (one_mul _)

theorem projected_interpolation (he : Ordered D e) (hB : IsCompact B) (h : sections D B)
    (k : ℕ) (L : V k →L[ℝ] ℝ) (hl : ‖L‖ ≤ 1)
    {m : ℕ} (hm : 0 < m) {A H : ℝ} (ha : 0 ≤ A) (hu : ∀ x, ‖h.val k x‖ ≤ A)
    (hH : homogeneous μ hB (k+m) h ≤ H)
    (t : List I) (hj : 0 < t.length) (hj' : t.length ≤ m) :
    (moment μ (power m t.length) (derivatives (t.map e) (L ∘ h.val k))) ^
      (power m t.length)⁻¹ ≤ level m A H t.length := by
  have hh := apply_nonneg (homogeneous μ (D := D) hB (k+m)) h
  have hf : ContDiff ℝ ∞ (L ∘ h.val k) := L.contDiff.comp (smooth h k)
  have hk := (compact_component hB h k).comp_left (g := ⇑L) (map_zero L)
  apply directional μ hm e hf hk ha (hh.trans hH) _ _ t hj hj'
  · intro x
    rw [← Real.norm_eq_abs]
    exact (L.le_of_opNorm_le_of_le hl (hu x)).trans_eq (one_mul _)
  · intro s hs
    have hbound := projected_terminal μ he hB h k L hl s
    rw [hs] at hbound
    exact hbound.trans (pow_le_pow_left₀ hh hH 2)

end HaefligerThurston.Factor.Jets

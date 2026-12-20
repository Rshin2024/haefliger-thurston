import WeightedCEWindowResidual

/-!
# The lower-degree split as an operator on the larger support

The lower homotopy is extended by zero in the extra top degree.
This makes its split preserve the larger support even away from the
separated subcomplex. On the latter, the extra degree is never needed.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open Grading ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {G : Grading L}
  {n p q k : ℕ} {H : E L →ₗ[ℚ] E L} {θ : L →ₗ[ℚ] L} {u v z : E L}
  {I A J O T : Submodule ℚ L}

lemma Moves.splitRec_support (h : Moves A T n H) (ha : ∀ x, θ x ∈ A) (sub : A ≤ T)
    (hk : p+k ≤ n) (hz : z ∈ W T k) (hu : u ∈ W A p) (hv : v ∈ W T q) :
    splitRec θ H z u v ∈ W T (p+q+k+1) := by
  induction hz using W_induction generalizing p q u v with
  | scalar r =>
    rw [Algebra.algebraMap_eq_smul_one,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
      splitRec_one,show p+q+0+1=p+1+q by omega]
    exact Submodule.smul_mem _ _ (join_mem (h _ (by omega) _ hu) hv)
  | add _ _ _ _ _ h1 h2 =>
    rw [map_add,LinearMap.add_apply,LinearMap.add_apply]
    exact Submodule.add_mem _ (h1 hk hu hv) (h2 hk hu hv)
  | cons k x _ hx _ ih =>
    rw [splitRec_cons]
    apply Submodule.add_mem
    · rw [show p+q+(k+1)+1=p+1+q+k+1 by omega]
      exact ih (p := p+1) (by omega) (snoc_mem hu (ha x)) (σ_mem hv)
    · rw [show p+q+(k+1)+1=p+(q+1)+k+1 by omega]
      exact ih (by omega) hu (snoc_mem hv (T.sub_mem hx (sub (ha x))))

lemma Moves.split (h : Moves A T n H) (ha : ∀ x, θ x ∈ A) (sub : A ≤ T) :
    Moves T T n (splitH θ H) := by
  intro k hk z hz
  have e := h.splitRec_support ha sub (p := 0) (q := 0) (by omega) hz unit_mem unit_mem
  simp only [Nat.zero_add] at e
  exact e

lemma split_zero (h : H 1 = 0) (θ : L →ₗ[ℚ] L) : splitH θ H 1 = 0 := by
  change splitRec θ H 1 1 1 = 0
  rw [splitRec_one,h,zero_mul]

lemma overwrite_zero (H : E L →ₗ[ℚ] E L) : overwrite 0 H 0 1 = 0 :=
  overwrite_on H 0 unit_mem

lemma normalize_move (h : ∀ k, 1 ≤ k → k ≤ n → ∀ z ∈ W I k, H z ∈ W J (k+1)) :
    Moves I J n (overwrite 0 H 0) := by
  intro k hk z hz
  cases k with
  | zero => rw [overwrite_on H 0 (W_mono le_top hz),LinearMap.zero_apply]; exact Submodule.zero_mem _
  | succ k => rw [overwrite_off H 0 (W_mono le_top hz) (by omega)]; exact h _ (by omega) hk _ hz

lemma ContractsOn.promote (h : ContractsOn A J n H) :
    ContractsOn A J n (overwrite (n+1) H 0) := by
  intro k hp hk z hz
  have e : d z ∈ W ⊤ (k-1) := by
    cases k with
    | zero => omega
    | succ k => exact d_mem stable_top (W_mono le_top hz)
  rw [overwrite_off _ _ (W_mono le_top hz) (by omega),overwrite_off _ _ e (by omega)]
  exact h k hp hk _ hz

lemma promoted_zero (h : H 1 = 0) (n : ℕ) : overwrite (n+1) H 0 1 = 0 := by
  rw [overwrite_off H 0 unit_mem (by omega),h]

lemma promoted_moves (h : ContractsOn A J n H) (zero : H 1 = 0) (sub : J ≤ T) :
    Moves A T (n+1) (overwrite (n+1) H 0) := by
  intro k hk z hz
  rcases Nat.eq_or_lt_of_le hk with rfl|hlt
  · rw [overwrite_on _ _ (W_mono le_top hz),LinearMap.zero_apply]
    exact Submodule.zero_mem _
  · rw [overwrite_off H 0 (W_mono le_top hz) (by omega)]
    cases k with
    | zero =>
      rw [W_zero] at hz
      obtain ⟨r,rfl⟩ := Submodule.mem_one.mp hz
      rw [Algebra.algebraMap_eq_smul_one,map_smul,zero,smul_zero]
      exact Submodule.zero_mem _
    | succ k => exact W_mono sub (h _ (by omega) (by omega) _ hz).2

def UniformLocal (G : Grading L) (I J : Submodule ℚ L) (n : ℕ) : Prop :=
  ∃ C : ℤ, 1 ≤ C ∧ ∀ b : ℤ, 1 ≤ b → ∃ H,
    H 1 = 0 ∧ ContractsOn I J n H ∧ Window G (C*b) b n H

theorem uniform_step (h : UniformLocal G A J n) (ia : I ≤ A) (aj : A ≤ J) (jt : J ≤ T)
    (ht : G.Graded θ) (ha : ∀ x, θ x ∈ A)
    (iθ : ∀ x ∈ I, θ x = x) (oθ : ∀ x ∈ O, θ x = 0) :
    ∃ C : ℤ, 1 ≤ C ∧ ∀ b : ℤ, 1 ≤ b → ∃ S : LocalStep I A J O n,
      S.h 1 = 0 ∧ Moves T T (n+1) S.h ∧ Window G (C*b) b (n+1) S.h := by
  obtain ⟨C,hC,f⟩ := h
  refine ⟨C,hC,?_⟩
  intro b hb
  obtain ⟨H,h0,c,w⟩ := f b hb
  let S : LocalStep I A J O n :=
    ⟨θ,overwrite (n+1) H 0,ia,aj,ha,iθ,oθ,fun p hp hk u hu => (c.promote _ hp hk u hu).2,
      fun p hp hk u hu => (c.promote _ hp hk u hu).1⟩
  exact ⟨S,split_zero (promoted_zero h0 n) θ,(promoted_moves c h0 jt).split ha (aj.trans jt),
    w.promote.split ht (le_mul_of_one_le_left (by omega) hC)⟩

end
end HaefligerThurston.WeightedCE

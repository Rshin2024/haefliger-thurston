import WeightedCEUnion
import Mathlib.Data.Fintype.Powerset

/-!
# Partitioning exterior chains by the set of charts visited

A finite-set accumulator collects the chart labels of the factors.
Two insertions commute in the accumulator and anticommute in the wedge.
Consequently this construction descends to exterior powers even when
the chosen local maps depend on the visited set.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open ExteriorAlgebra

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {ι : Type} [Fintype ι] [DecidableEq ι]
  {p : ℕ} {I R : Submodule ℚ L} {z : E L}

structure Partition (ι L : Type) [Fintype ι] [LieRing L] [LieAlgebra ℚ L] where
  θ : ι → L →ₗ[ℚ] L
  total : ∀ x, ∑ i, θ i x = x

namespace Partition
variable (P : Partition ι L)

def place : L →ₗ[ℚ] (Finset ι → E L) →ₗ[ℚ] (Finset ι → E L) :=
  LinearMap.mk₂ ℚ (fun x F A => ∑ i, ExteriorAlgebra.ι ℚ (P.θ i x) * F (insert i A))
    (by intro x y F; funext A; simp [add_mul,Finset.sum_add_distrib])
    (by intro r x F; funext A; simp [Finset.smul_sum])
    (by intro x F G; funext A; simp [mul_add,Finset.sum_add_distrib])
    (by intro r x F; funext A; simp [Finset.smul_sum])

lemma place_apply (x : L) (F : Finset ι → E L) (A : Finset ι) :
    P.place x F A = ∑ i, ExteriorAlgebra.ι ℚ (P.θ i x) * F (insert i A) := rfl

lemma place_sq (x : L) (F : Finset ι → E L) : P.place x (P.place x F) = 0 := by
  funext A
  rw [Pi.zero_apply]
  suffices e : P.place x (P.place x F) A + P.place x (P.place x F) A = 0 by
    rw [← two_smul ℚ] at e
    exact (smul_eq_zero.mp e).resolve_left (by norm_num)
  simp only [P.place_apply,Finset.mul_sum]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j _
  rw [Finset.insert_comm j i,swap]

def collect (K : Finset ι) : E L →ₗ[ℚ] (Finset ι → E L) :=
  CliffordAlgebra.foldr 0 P.place (by intro x F; rw [P.place_sq]; simp)
    (fun A => if A = K then 1 else 0)

def piece (K : Finset ι) : E L →ₗ[ℚ] E L where
  toFun z := P.collect K z ∅
  map_add' := by intros; simp
  map_smul' := by intros; simp

lemma collect_scalar (K A : Finset ι) (r : ℚ) :
    P.collect K (algebraMap ℚ _ r) A = if A=K then algebraMap ℚ _ r else 0 := by
  rw [collect,CliffordAlgebra.foldr_algebraMap,Pi.smul_apply,Algebra.algebraMap_eq_smul_one]
  split <;> simp

lemma collect_cons (K A : Finset ι) (x : L) (z : E L) :
    P.collect K (ExteriorAlgebra.ι ℚ x * z) A = ∑ i, ExteriorAlgebra.ι ℚ (P.θ i x) * P.collect K z (insert i A) := by
  unfold collect; rw [CliffordAlgebra.foldr_mul,CliffordAlgebra.foldr_ι]; rfl

lemma collect_sum (z : E L) (A : Finset ι) : ∑ K, P.collect K z A = z := by
  induction z using CliffordAlgebra.left_induction generalizing A with
  | algebraMap r => simp [P.collect_scalar]
  | add x y hx hy =>
    simp only [map_add,Pi.add_apply,Finset.sum_add_distrib,hx,hy]
  | ι_mul z x ih =>
    simp only [P.collect_cons]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,ih,← Finset.sum_mul,← map_sum,P.total]

theorem piece_sum (z : E L) : ∑ K, P.piece K z = z := P.collect_sum z ∅

lemma collect_control (K A : Finset ι) (hz : z ∈ W I p) (active : ι → Prop)
    (image : ∀ i ∈ K, ∀ x ∈ I, P.θ i x ∈ R)
    (kill : ∀ i, ¬active i → ∀ x ∈ I, P.θ i x = 0) :
    P.collect K z A ∈ W R p ∧
    (P.collect K z A ≠ 0 → A ⊆ K ∧ K.card ≤ A.card+p ∧ ∀ i ∈ K, i ∉ A → active i) := by
  induction hz using W_induction generalizing A with
  | scalar r =>
    rw [P.collect_scalar]
    split
    · rename_i e
      subst A
      exact ⟨scalar_mem _,fun _ => ⟨Finset.Subset.refl _,le_rfl,fun i hi hn => (hn hi).elim⟩⟩
    · exact ⟨Submodule.zero_mem _,fun e => (e rfl).elim⟩
  | add p a b _ _ ha hb =>
    rw [map_add,Pi.add_apply]
    refine ⟨Submodule.add_mem _ (ha A).1 (hb A).1,?_⟩
    intro e
    by_cases h : P.collect K a A = 0
    · rw [h,zero_add] at e
      exact (hb A).2 e
    · exact (ha A).2 h
  | cons p x w hx _ ih =>
    rw [P.collect_cons]
    constructor
    · apply Submodule.sum_mem
      intro i _
      by_cases e : P.collect K w (insert i A) = 0
      · rw [e,mul_zero]; exact Submodule.zero_mem _
      obtain ⟨hsub,_⟩ := (ih (insert i A)).2 e
      exact cons_mem (image i (hsub (Finset.mem_insert_self _ _)) x hx) (ih _).1
    · intro e
      obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
      have q : P.collect K w (insert i A) ≠ 0 := by intro h; rw [h,mul_zero] at hi; contradiction
      obtain ⟨sub,le,act⟩ := (ih (insert i A)).2 q
      refine ⟨(Finset.insert_subset_iff.mp sub).2,?_,?_⟩
      · have := Finset.card_insert_le i A; omega
      · intro j hj hj'
        by_cases h : j=i
        · subst j
          by_contra na
          rw [kill i na x hx,map_zero,zero_mul] at hi
          contradiction
        · exact act j hj (by simp [h,hj'])

theorem piece_control (K : Finset ι) (hz : z ∈ W I p) (active : ι → Prop)
    (image : ∀ i ∈ K, ∀ x ∈ I, P.θ i x ∈ R)
    (kill : ∀ i, ¬active i → ∀ x ∈ I, P.θ i x = 0) :
    P.piece K z ∈ W R p ∧
    (P.piece K z ≠ 0 → K.card ≤ p ∧ ∀ i ∈ K, active i) := by
  obtain ⟨hm,h⟩ := P.collect_control K ∅ hz active image kill
  exact ⟨hm,fun e => ⟨by simpa using (h e).2.1,fun i hi => (h e).2.2 i hi (by simp)⟩⟩

end Partition
end
end HaefligerThurston.WeightedCE

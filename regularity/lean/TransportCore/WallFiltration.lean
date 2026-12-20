import TransportCore.WallTotal

/-! Triangularity and homogeneity of total boundaries. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}

open FiniteOrderTools.Refinement
variable {R : Type} [Ring R] {D : DGA A} {C : DGA R}
    {L : Shape D} {M : Shape C} {h : I → ℕ} {n r : ℕ} {z : I →₀ A}
    {g : I → I →₀ A}


lemma column_mem {V : Type} [AddCommGroup V] (f : (I →₀ A) →+ V)
    {P : AddSubgroup V} (e : ∀ i ∈ z.support, f (single i (z i)) ∈ P) :
    f z ∈ P := by
  rw [←Finsupp.sum_single z]
  rw [Finsupp.sum,map_sum]
  exact sum_mem e

lemma column_eq {V : Type} [AddCommGroup V] (f p : (I →₀ A) →+ V)
    (e : ∀ i ∈ z.support, f (single i (z i)) = p (single i (z i))) : f z = p z := by
  rw [←Finsupp.sum_single z,Finsupp.sum,map_sum,map_sum]
  exact Finset.sum_congr rfl e

lemma primary_low (D : DGA A) (a : z ∈ low A h r) : primary D h z ∈ low A h r :=
  diag_low _ a

lemma extension_low (dg : Decreases h g) (a : z ∈ low A h (r+1)) : extend g z ∈ low A h r := by
  apply column_mem
  intro i hi
  rw [extend_single]
  exact low_mono (Nat.le_of_lt_succ (low_iff.mp a i hi)) (act_low _ (dg i))

lemma total_low (D : DGA A) (dg : Decreases h g) (a : z ∈ low A h r) :
    total D h g z ∈ low A h r :=
  (low _ _ _).add_mem (primary_low _ a) (extension_low dg (low_mono (Nat.le_succ _) a))

lemma primary_graded (a : z ∈ graded L h n) :
    primary D h z ∈ graded L h (n-1) := by
  apply column_mem
  intro i hi
  have t := degree_entry a _ hi
  rw [primary,diag_single,AddMonoidHom.comp_apply]
  by_cases e : h i = n
  · have u : z i ∈ L.grade 0 := by simpa only [e,Nat.sub_self] using t.2
    rw [L.bottom u,map_zero,single_zero]
    exact AddSubgroup.zero_mem _
  · have u := L.down' t.2
    have p := t.1
    exact single_degree L h (by omega) (sign_mem _ u)

lemma extension_graded (dg : Decreases h g) (wg : Weights L h g) (a : z ∈ graded L h n) :
    extend g z ∈ graded L h (n-1) := by
  apply column_mem
  intro i hi
  rw [extend_single]
  by_cases e : h i = 0
  · have w := dg i
    rw [e] at w
    rw [low_zero w,map_zero]
    exact AddSubgroup.zero_mem _
  · obtain ⟨p,v⟩ := degree_entry a _ hi
    rw [show n-1 = (h i-1) + (n-h i) by omega]
    exact act_graded (wg i) v

lemma total_graded (dg : Decreases h g) (wg : Weights L h g) (a : z ∈ graded L h n) :
    total D h g z ∈ graded L h (n-1) :=
  (graded _ _ _).add_mem (primary_graded a) (extension_graded dg wg a)

lemma total_bottom (dg : Decreases h g) (a : z ∈ graded L h 0) :
    total D h g z = 0 := by
  rw [total,AddMonoidHom.add_apply,low_zero (extension_low dg (depth a)),add_zero]
  ext i
  rw [p_coeff,zero_apply]
  by_cases e : z i = 0
  · simp [e]
  · have v : z i ∈ L.grade 0 := by
      simpa using (degree_entry a i (mem_support_iff.mpr e)).2
    rw [L.bottom v,map_zero]

end FiniteOrderTools.Wall

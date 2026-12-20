import AffinePlotLocalOne

/-!
# Every smooth edge bounds in all finite-dimensional real spaces

Bisecting an interval plot changes the chain by the boundary of
a triangle in its original parameter interval. A finite number of
bisections puts each edge in the affine chart at the order required
by the local vanishing result.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot
open Rapid

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def halfAt (i : Fin (n+1)) : Fin (n+1) → Point n := fun j => midpoint (corner i) (corner j)

lemma bary_halfAt (i : Fin (n+1)) (t : Point n) :
    bary (halfAt i) t = midpoint (corner i) t := by
  apply Subtype.ext
  funext j
  rw [bary_at,midpoint_apply]
  simp_rw [halfAt,midpoint_apply,mul_add,Finset.sum_add_distrib]
  rw [← Finset.sum_mul,weights,one_mul]
  have e (k : Fin (n+1)) : t.val k * (1/2 * (corner k).val j) =
      1/2 * (t.val k * (corner k).val j) := by ring
  simp_rw [e]
  rw [← Finset.mul_sum]
  simp [Pi.single_apply]

lemma halfAt_dist (i : Fin (n+1)) (t u : Point n) :
    dist (bary (halfAt i) t).val (bary (halfAt i) u).val =
      (1/2:ℝ) * dist t.val u.val := by
  rw [bary_halfAt,bary_halfAt]
  change dist ((1/2:ℝ) • (corner i).val + (1/2:ℝ) • t.val)
    ((1/2:ℝ) • (corner i).val + (1/2:ℝ) • u.val) = _
  rw [dist_add_left,dist_eq_norm,← smul_sub,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),dist_eq_norm]

lemma halfAt_zero :
    halfAt (0:Fin 2) = ![corner 0,midpoint (corner 0) (corner 1)] := by
  funext i
  fin_cases i
  · apply Subtype.ext
    change (1/2:ℝ) • (corner (0:Fin 2)).val + (1/2:ℝ) • (corner (0:Fin 2)).val = _
    rw [← add_smul]
    norm_num
  · rfl

lemma halfAt_one :
    halfAt (1:Fin 2) = ![midpoint (corner 0) (corner 1),corner 1] := by
  funext i
  fin_cases i
  · exact Subtype.ext (add_comm _ _)
  · apply Subtype.ext
    change (1/2:ℝ) • (corner (1:Fin 2)).val + (1/2:ℝ) • (corner (1:Fin 2)).val = _
    rw [← add_smul]
    norm_num

lemma bisect (σ : Plot E 1) :
    project (atom σ) = project (atom (σ.pull (halfAt (0:Fin 2)))) +
      project (atom (σ.pull (halfAt (1:Fin 2)))) := by
  have h := project_boundary (triangle σ (corner 0) (midpoint (corner 0) (corner 1)) (corner 1))
  simp only [d_triangle,edge,pull1,map_add,map_sub,← halfAt_zero,← halfAt_one] at h
  symm
  exact sub_eq_zero.mp (by rw [← h]; abel)

variable [FiniteDimensional ℝ E] {b m k : ℕ}

lemma AtLevel.half {σ : Plot E n} (h : AtLevel b m (k+1) σ) (i : Fin (n+1)) :
    AtLevel b m k (σ.pull (halfAt i)) := by
  intro t u htu
  rw [Plot.pull_ratio]
  apply h
  rw [pow_succ',halfAt_dist]
  exact mul_le_mul_of_nonneg_left htu (by norm_num)

lemma edge_zero_of_level (h : ∀ x ∈ (scale E).U b m, class₁ x = 0)
    (σ : Plot E 1) (hσ : AtLevel b m k σ) : project (atom σ) = 0 := by
  induction k generalizing σ with
  | zero =>
    rw [Prism.straight_edge hσ.thin]
    apply h
    have he := (hσ.all (corner 0) (last 1)).1
    rwa [σ.based,inv_one,mul_one] at he
  | succ k ih =>
    rw [bisect σ,ih _ (hσ.half 0),ih _ (hσ.half 1),add_zero]

lemma edge_zero (σ : Plot E 1) : project (atom σ) = 0 := by
  obtain ⟨b,hb⟩ := σ.support
  obtain ⟨m,hm⟩ := class₁_small E b
  obtain ⟨k,hk⟩ := reaches_level σ hb m
  exact edge_zero_of_level hm σ hk

/-- There is only one vertex. Every integral one-chain is a cycle,
and all such chains bound. -/
theorem degree_one (v : Chain E 1) : ∃ w : Chain E 2, d₂ w = v := by
  have eq : project v = (0 : Chain E 1 →ₗ[ℤ] FirstQuotient E) v := by
    apply on_support
    exact fun σ _ => edge_zero σ
  exact (project_zero v).mp eq

end HaefligerThurston.AffinePlot

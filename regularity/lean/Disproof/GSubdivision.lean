import FiniteDirect.StripMesh
import FiniteDirect.StripHomology

/-!
# Relative affine subdivision

The subdivision of a filling changes its boundary. Subtract the homotopy
on that boundary. Every simplex of the correction is an affine restriction
of a boundary simplex, so it retains any affine-stable predicate.
-/

noncomputable section
namespace HTNegative.Reverse
open FiniteOrderTools FiniteOrderTools.Strip
open FiniteOrderTools.AffinePlot.Stairs FiniteOrderTools.Refinement.Tuples Finsupp

/-- The support condition on each vector suffices on arbitrary raw chains. -/
lemma render_supported {A B : Type} {m : ℕ} (F : (Fin m → A) → B →₀ ℤ)
    (P : B → Prop) (h : ∀ v, F v ∈ supported ℤ ℤ {y | P y}) (z : Raw A) :
    render F z ∈ supported ℤ ℤ {y | P y} := by
  let T := supported ℤ ℤ {y | P y}
  induction z using FreeAbelianGroup.induction_on with
  | zero => rw [map_zero]; exact T.zero_mem
  | neg _ ih => rw [map_neg]; exact T.neg_mem ih
  | add _ _ ih ik => rw [map_add]; exact T.add_mem ih ik
  | of l =>
    change render F (word l) ∈ T
    by_cases e : l.length = m
    · obtain ⟨v,rfl⟩ := vector_of_length l e
      rw [render_vector]
      exact h v
    · rw [render_zero _ e]
      exact T.zero_mem

variable {X : Obj} {n : ℕ}

/-- The affine subdivision homotopy preserves predicates under restriction. -/
lemma track_supported (f : Affine X) (P : ∀ {j : ℕ}, X.simplex j → Prop)
    (hp : ∀ {i j} {x : X.simplex j}, P x →
      ∀ v : V i → AffinePlot.Point j, P (f.read v x))
    (z : X.Ch n) (hz : ∀ x ∈ z.support, P x) (a : ℕ) :
    f.track n a z ∈ supported ℤ ℤ {y : X.simplex (n+1) | P y} := by
  let T := supported ℤ ℤ {y : X.simplex (n+1) | P y}
  rw [Obj.expand z,map_sum]
  apply T.sum_mem
  intro x hx
  rw [map_zsmul,f.track_gen,Affine.draw]
  apply T.smul_mem
  apply render_supported
  intro v
  exact single_mem_supported ℤ 1 (hp (hz x hx) v)

/-- Refine a chain without changing its boundary, assuming this boundary
already has the desired property and sufficiently fine pieces have it. -/
theorem relative_subdivide_succ {k : ℕ} (f : Affine X) (P : ∀ {j : ℕ}, X.simplex j → Prop)
    (hp : ∀ {i j} {x : X.simplex j}, P x →
      ∀ v : V i → AffinePlot.Point j, P (f.read v x))
    (z : X.Ch (k+1)) (hz : ∀ x ∈ (X.d k z).support, P x)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x ∈ z.support, ∀ v : V (k+1) → AffinePlot.Point (k+1),
      (∀ i j, dist (v i).val (v j).val < δ) → P (f.read v x)) :
    ∃ w : X.Ch (k+1), X.d k w = X.d k z ∧ ∀ x ∈ w.support, P x := by
  have u : 0 < ((k+1:ℕ):ℝ) := by positivity
  obtain ⟨a,ha⟩ := exists_pow_lt_of_lt_one (div_pos hδ u) (by norm_num : (1:ℝ)/2 < 1)
  refine ⟨z + X.d (k+1) (f.track (k+1) a z),?_,?_⟩
  · rw [map_add,X.d_sq,add_zero]
  · have he : z + X.d (k+1) (f.track (k+1) a z) =
        f.divide (k+1) a z - f.track k a (X.d k z) := by
      apply eq_sub_iff_add_eq.mpr
      rw [add_assoc,f.track_d,add_sub_cancel]
    rw [he]
    let T := supported ℤ ℤ {x : X.simplex (k+1) | P x}
    have hd : f.divide (k+1) a z ∈ T :=
      fun _ hy => f.divide_support z P a ((lt_div_iff₀' u).mp ha) h _ hy
    have hc := T.sub_mem hd (track_supported f P hp (X.d k z) hz a)
    exact fun _ hy => hc hy

/-- Relative subdivision indexed by the degree of a positive-dimensional boundary. -/
theorem relative_subdivide {k : ℕ} (f : Affine X) (P : ∀ {j : ℕ}, X.simplex j → Prop)
    (hp : ∀ {i j} {x : X.simplex j}, P x →
      ∀ v : V i → AffinePlot.Point j, P (f.read v x))
    (z : X.Ch (k+2)) (hz : ∀ x ∈ (X.d (k+1) z).support, P x)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x ∈ z.support, ∀ v : V (k+2) → AffinePlot.Point (k+2),
      (∀ i j, dist (v i).val (v j).val < δ) → P (f.read v x)) :
    ∃ w : X.Ch (k+2), X.d (k+1) w = X.d (k+1) z ∧ ∀ x ∈ w.support, P x :=
  relative_subdivide_succ (k := k+1) f P hp z hz hδ h

end HTNegative.Reverse

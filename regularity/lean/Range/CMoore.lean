import Range.CMooreStep

/-! Normalization of integral cycles with control on the labels of every remaining term. -/
noncomputable section
namespace HTRange
open FiniteOrderTools FiniteOrderTools.Placement.Linear

variable {M : Model} {k : ℕ}

namespace MooreStep

theorem good_sub_pull {p : ℕ} (Good : M.obj p → Prop)
    (stable : ∀ x, Good x → ∀ u : Fin (p+1) → Fin (p+1), Good (M.pull x u))
    (u : Fin (p+1) → Fin (p+1)) (z : M.C p) (hz : ∀ x ∈ z.support, Good x) :
    ∀ x ∈ (z - pullLin M u z).support, Good x := by
  intro x hx
  by_contra bad
  let F : M.C p →ₗ[ℤ] ℤ := (Finsupp.lapply x).comp (LinearMap.id - pullLin M u)
  apply (Finsupp.mem_support_iff.mp hx)
  change F z = (0 : M.C p →ₗ[ℤ] ℤ) z
  apply AffinePlot.on_support
  intro y hy
  have ne : x ≠ y := fun e => bad (e.symm ▸ hz y hy)
  have ne' : x ≠ M.pull y u := fun e => bad (e.symm ▸ stable y (hz y hy) u)
  change (Model.basis y - pullLin M u (Model.basis y)) x = 0
  rw [pullLin_basis, Finsupp.sub_apply, Model.basis, Model.basis,
      Finsupp.single_eq_of_ne ne, Finsupp.single_eq_of_ne ne', sub_self]

theorem cycle_of_boundary {x z : M.C (k+1)} {w : M.C (k+2)}
    (h : x - z = M.bd (k+1) w) (hz : M.bd k z = 0) : M.bd k x = 0 := by
  have d : M.bd k (M.bd (k+1) w) = 0 := by
    apply M.insert_injective k
    rw [Model.insert_bd, Model.insert_bd, M.d_sq, map_zero]
  have e := congrArg (M.bd k) h
  rwa [map_sub, hz, sub_zero, d] at e

private theorem twice {A : Type} [AddCommGroup A] (i : ℕ) (x : A) :
    (-1 : ℤ)^i • ((-1 : ℤ)^i • x) = x := by
  rw [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]

/-- Enforce the first m face conditions, recording one chain for the accumulated correction. -/
theorem run (Good : M.obj (k+1) → Prop)
    (stable : ∀ x, Good x → ∀ u : Fin (k+2) → Fin (k+2), Good (M.pull x u))
    (z : M.C (k+1)) (hz : M.bd k z = 0) (hgood : ∀ x ∈ z.support, Good x)
    (m : ℕ) (hm : m ≤ k+1) :
    ∃ x : M.C (k+1), ∃ w : M.C (k+2), x - z = M.bd (k+1) w ∧
      (∀ j : Fin (k+2), j.val < m → faceCFinsupp M j x = 0) ∧
      ∀ y ∈ x.support, Good y := by
  induction m with
  | zero =>
      exact ⟨z, 0, by rw [sub_self, map_zero], fun _ h => (Nat.not_lt_zero _ h).elim, hgood⟩
  | succ m ih =>
      obtain ⟨x, w, hw, he, hg⟩ := ih (Nat.le_of_succ_le hm)
      let i : Fin (k+1) := ⟨m, hm⟩
      have early : ∀ j : Fin (k+2), j < i.castSucc → faceCFinsupp M j x = 0 := he
      have hx := cycle_of_boundary hw hz
      refine ⟨x - pullLin M i.predAbove (faceCFinsupp M i.castSucc x),
        w - (-1 : ℤ)^i.val • pullLin M i.castSucc.predAbove x, ?_, ?_, ?_⟩
      · rw [map_sub, map_zsmul, repeat_boundary i x hx early, twice, ← hw]
        exact sub_right_comm _ _ _
      · exact fun j hj => erase_faces i x early j (Nat.le_of_lt_succ hj)
      · unfold faceCFinsupp
        rw [pullLin_comp]
        exact good_sub_pull Good stable _ x hg

/-- The last face vanishes by the cycle equation once all earlier faces vanish. -/
theorem last_face {x : M.C (k+1)} (hx : M.bd k x = 0)
    (he : ∀ j : Fin (k+2), j.val < k+1 → faceCFinsupp M j x = 0) : Moore M x := by
  rw [bd_eq_sum_faceCFinsupp, Fin.sum_univ_castSucc] at hx
  have h : (∑ j : Fin (k+1), (-1 : ℤ)^j.castSucc.val • faceCFinsupp M j.castSucc x) = 0 :=
    Finset.sum_eq_zero fun j _ => by rw [he j.castSucc j.isLt, smul_zero]
  rw [h, zero_add] at hx
  have e := congrArg (fun y : M.C k => (-1 : ℤ)^(Fin.last (k+1)).val • y) hx
  rw [twice, smul_zero] at e
  apply moore_iff.mpr
  intro j
  cases j using Fin.lastCases with
  | last => exact e
  | cast j => exact he _ j.isLt

end MooreStep

/-- A cycle can be made Moore by subtracting boundaries of repeated-vertex chains.
The labels retain any property stable under precomposition by vertex lists. -/
theorem moore_normalize (Good : M.obj (k+1) → Prop)
    (stable : ∀ x, Good x → ∀ u : Fin (k+2) → Fin (k+2), Good (M.pull x u))
    (z : M.C (k+1)) (hz : M.bd k z = 0) (hgood : ∀ x ∈ z.support, Good x) :
    ∃ z' : M.C (k+1), ∃ w : M.C (k+2),
      z' - z = M.bd (k+1) w ∧ Moore M z' ∧ ∀ x ∈ z'.support, Good x := by
  obtain ⟨x, w, hw, he, hg⟩ := MooreStep.run Good stable z hz hgood (k+1) le_rfl
  exact ⟨x, w, hw, MooreStep.last_face (MooreStep.cycle_of_boundary hw hz) he, hg⟩

end HTRange

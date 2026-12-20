import Disproof.GMany
import Disproof.MCard
import Disproof.GEvaluation

/-! A label system that recovers every cycle must have at least continuum cardinality. -/
noncomputable section
namespace HTNegative.Reverse
open FiniteOrderTools Strip Cardinal

theorem cardinal_lift {X : Obj} {m : ℕ} {I : Type} [Nonempty I]
    (h : ManyCycles X m) (F : X.simplex (m+1) → I)
    (L : X.simplex (m+1) → X.Ch (m+1))
    (hf : ∀ x y, F x = F y → ∃ w, X.d (m+1) w = L x - L y)
    (hl : ∀ z : X.Ch (m+1), X.d m z = 0 → Finsupp.linearCombination ℤ L z = z) :
    2 ^ Cardinal.aleph0 ≤ Cardinal.mk I := by
  classical
  have factor : Function.FactorsThrough (fun x => quotient X m (L x)) F := by
    intro x y e
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact quotient_zero.mpr (hf x y e)
  let A := Function.extend F (fun x => quotient X m (L x)) (fun _ => 0)
  let C : X.Ch (m+1) →ₗ[ℤ] (I →₀ ℤ) :=
    Finsupp.linearCombination ℤ (fun x => Finsupp.single (F x) (1 : ℤ))
  have recover (u : X.Ch (m+1)) (hu : X.d m u = 0) :
      Finsupp.linearCombination ℤ A (C u) = quotient X m u := by
    have e := Obj.on_support ((Finsupp.linearCombination ℤ A).comp C)
      ((quotient X m).comp (Finsupp.linearCombination ℤ L)) u
    simp only [LinearMap.comp_apply, hl u hu] at e
    apply e
    intro x _
    simp only [C, Obj.gen, Finsupp.linearCombination_single, one_smul]
    exact factor.extend_apply _ x
  obtain ⟨z,hz,hn⟩ := h
  have inj : Function.Injective (fun b => C (z b)) := by
    intro b c he
    by_contra hne
    have ht : Function.Injective ![b,c] := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp [hne, Ne.symm hne]
    have eq : quotient X m (z b - z c) = 0 := by
      rw [map_sub, ← recover _ (hz b), ← recover _ (hz c)]
      exact sub_eq_zero.mpr (congrArg (Finsupp.linearCombination ℤ A) he)
    obtain ⟨w,hw⟩ := quotient_zero.mp eq
    apply hn 2 ![b,c] ht ![1,-1] 0 (by simp) w
    rw [hw, Fin.sum_univ_two]
    simp [sub_eq_add_neg]
  have bound := mk_le_of_injective inj
  rw [M.binary_card, mk_finsupp_of_infinite'] at bound
  rcases le_max_iff.mp bound with hI|hZ
  · exact hI
  · exact ((Cardinal.cantor ℵ₀).not_ge (hZ.trans mk_le_aleph0)).elim

end HTNegative.Reverse

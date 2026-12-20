import Family.MClass
import Family.MPrism
import Family.MHalfLoop
import Family.MHalves

/-! # Evaluating a cocycle on homotopy classes of based simplices -/
noncomputable section
namespace HTFamily.M
open FiniteOrderTools.Hur
open scoped Topology unitInterval

variable {Y A : Type} [TopologicalSpace Y] [AddCommGroup A]

/-- The sides of the homotopy prism are the sides of the constant prism. -/
private lemma based_value {k : ℕ} {y : Y} (w : C(S (k+1),Y) → A)
    (hw : ∀ g : C(S (k+2),Y), ∑ i : Fin (k+3), (-1 : ℤ)^i.val • w (face i g) = 0)
    {f g : BasedSimplex (k+1) y} (e : classOf f = classOf g) :
    w f.val = w g.val := by
  obtain ⟨t, ht⟩ := prism_formula w hw
  obtain ⟨H, h₀, h₁, hR⟩ := classOf_eq.mp e
  let K : C(I × S (k+1), Y) := ContinuousMap.const _ y
  have hs (i : Fin (k+2)) :
      H.comp ((ContinuousMap.id I).prodMap (FiniteOrderTools.Hur.insert i)) =
        K.comp ((ContinuousMap.id I).prodMap (FiniteOrderTools.Hur.insert i)) := by
    apply ContinuousMap.ext
    intro p
    exact hR p.1 _ ⟨i, insert_zero i p.2⟩
  have hz := ht K
  change w (ContinuousMap.const _ y) = w (ContinuousMap.const _ y) + _ at hz
  have hz' := add_left_cancel (hz.symm.trans (add_zero _).symm)
  have hh := ht H
  have e₀ : H.comp ((ContinuousMap.const _ (0:I)).prodMk (ContinuousMap.id _)) = f.val :=
    ContinuousMap.ext h₀
  have e₁ : H.comp ((ContinuousMap.const _ (1:I)).prodMk (ContinuousMap.id _)) = g.val :=
    ContinuousMap.ext h₁
  simp only [e₀, e₁, hs, hz', add_zero] at hh
  exact hh.symm

/-- A singular cocycle on based simplices is an additive function of the homotopy
class after subtracting its value on the constant simplex. -/
theorem based_factor {m : ℕ} (y : Y) (w : C(S (m+2),Y) → A)
    (hw : ∀ g : C(S (m+3),Y), ∑ i : Fin (m+4), (-1 : ℤ)^i.val • w (face i g) = 0) :
    ∃ L : Additive (π_ (m+2) Y y) →+ A, ∀ a : BasedSimplex (m+2) y,
      w a.val = L (classOf a) + w (still (m+2) y).val := by
  choose rep hrep using classOf_onto (k := m+2) y
  let F (x : Additive (π_ (m+2) Y y)) := w (rep x).val - w (still (m+2) y).val
  have value (a : BasedSimplex (m+2) y) :
      F (classOf a) = w a.val - w (still (m+2) y).val :=
    congrArg (fun z => z - w (still (m+2) y).val) (based_value w hw (hrep (classOf a)))
  have h0 : F 0 = 0 := by
    simpa only [classOf_still, sub_self] using value (still (m+2) y)
  have ha (x y' : Additive (π_ (m+2) Y y)) : F (x + y') = F x + F y' := by
    obtain ⟨f, hf, he, hl, hu⟩ := loop_halves (rep x).property (rep y').property
    have eq := classOf_trans (a := rep x) (b := rep y') (f := ⟨f, hf⟩) he
    rw [hrep, hrep, add_comm y' x] at eq
    rw [← eq, value]
    exact bisect w hw f (rep x).val (rep y').val hf hl hu
  refine ⟨{ toFun := F, map_zero' := h0, map_add' := ha }, fun a => ?_⟩
  change w a.val = F (classOf a) + _
  rw [value, sub_add_cancel]

end HTFamily.M

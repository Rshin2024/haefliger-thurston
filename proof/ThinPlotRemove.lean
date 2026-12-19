import ThinPlotRecover
import PlaceSlots

/-!
# Removing finitely many exceptional slots in an arbitrary degree

Binary detection uses only lower homology of the full arrays. The
ordinary group in the tested degree is used just on single slots.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid ThinArray AffinePlot Set Filter Refinement CategoryTheory.Limits

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a : Weight I} {p n : ℕ}

lemma singleton_mask (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (i : I) :
    mask a D P {i} = (axis a D P i).comp (evaluate a D P i) := by
  apply MapEq
  intro n x
  exact mask_one _ _

lemma singleton_class (ho : IsZero ((AffinePlot.simplicial (D × P)).homology
    (ModuleCat.of ℤ ℤ) (p+1))) (i : I) (z : (family a D P).complex.H (p+1)) :
    ((masks a D P).cut {i}).map (p+1) z = 0 := by
  change (mask a D P {i}).chain.map (p+1) z = 0
  rw [singleton_mask]
  have e : ((axis a D P i).comp (evaluate a D P i)).chain =
      (axis a D P i).chain.comp (evaluate a D P i).chain := by
    have h : ((axis a D P i).comp (evaluate a D P i)).linear =
        (axis a D P i).linear.comp (evaluate a D P i).linear :=
      AddMonoidHom.ext (fun _ => Model.Map.comp_linear _ _ _)
    unfold Model.Map.chain Assembly.ChainMap.comp
    congr
  rw [e,Assembly.ChainMap.comp_map,((ordinary_iff _ _).mp ho).elim
    ((evaluate a D P i).chain.map (p+1) z) 0,map_zero]

theorem finite_class (low : Lower a D P (p+1)) (ho : IsZero
    ((AffinePlot.simplicial (D × P)).homology (ModuleCat.of ℤ ℤ) (p+1)))
    {U : Set I} (h : U.Finite) (z : (family a D P).complex.H (p+1)) :
    ((masks a D P).cut U).map (p+1) z = 0 := by
  induction U, h using Set.Finite.induction_on with
  | empty => exact Assembly.Masks.empty_map _ _ _
  | @insert i s hi _ ih =>
    rw [Set.insert_eq,Assembly.Masks.split_map _ _ (masks_detect low)
      (Set.disjoint_singleton_left.mpr hi),singleton_class ho,ih,add_zero]

theorem retain_complement (low : Lower a D P (p+1)) (ho : IsZero
    ((AffinePlot.simplicial (D × P)).homology (ModuleCat.of ℤ ℤ) (p+1)))
    {U : Set I} (h : U.Finite) {z : (family a D P).A}
    (hz : z ∈ (family a D P).complex.cycles (p+1))
    (he : (mask a D P Uᶜ).linear z ∈ (family a D P).complex.bounds (p+1)) :
    z ∈ (family a D P).complex.bounds (p+1) := by
  let X := (family a D P).complex
  let x : X.cycles (p+1) := ⟨z,hz⟩
  apply (X.cls_zero _ x).mp
  apply masks_detect low U
  · exact finite_class low ho h _
  · rw [Assembly.ChainMap.map_cls]
    exact (X.cls_zero _ _).mpr he

lemma mask_insert (s : Finset I) (v : Chains a D P n) :
    (mask a D P (s : Set I)ᶜ).linear ((family a D P).insert n v) =
      (family a D P).insert n (chop s n v) := by
  let F := family a D P
  have he : v = ∑ σ ∈ v.support, v σ • generator σ := by
    simp only [generator,Finsupp.smul_single,smul_eq_mul,mul_one]
    exact v.sum_single.symm
  rw [he,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [map_zsmul,map_zsmul,map_zsmul,map_zsmul,chop_generator]
  change _ • (mask a D P _).linear (F.insert _ (Model.basis (M:=F) σ)) =
    _ • F.insert _ (Model.basis (M:=F) _)
  rw [Model.insert_basis,Model.insert_basis,Model.Map.linear_gen]
  rfl

lemma map_clean {M N : Model} (f : Model.Map M N) (z : M.A) :
    f.linear (M.clean z) = N.clean (f.linear z) := by
  apply Model.on_gen (f:=f.linear.comp M.clean) (g:=N.clean.comp f.linear)
  intro n x
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Model.clean_gen,
    Model.Map.linear_gen,Model.Map.linear_red,Model.clean_gen]

end HaefligerThurston.Placement.Linear

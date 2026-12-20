import ThinPlotDimension

/-!
# Joint detection by individual slots and the discrete tail

For comparisons of spatial motions no ordinary vanishing hypothesis
is needed in the degree of interest. It suffices for the two classes
to have the same images in each ordinary slot and in the tail.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Placement.Linear Tail

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a : Weight I} {p : ℕ}

lemma finite_detect (low : Lower a D P (p+1)) {z : (family a D P).complex.H (p+1)}
    (h : ∀ i, (Placement.Linear.evaluate a D P i).chain.map (p+1) z = 0)
    {U : Set I} (hu : U.Finite) : ((masks a D P).cut U).map (p+1) z = 0 := by
  induction U, hu using Set.Finite.induction_on with
  | empty => exact Assembly.Masks.empty_map _ _ _
  | @insert i s hi _ ih =>
    rw [Set.insert_eq,Assembly.Masks.split_map _ _ (masks_detect low)
      (Set.disjoint_singleton_left.mpr hi),ih,add_zero]
    change (Placement.Linear.mask a D P {i}).chain.map (p+1) z = 0
    rw [singleton_mask]
    have e : ((Placement.Linear.axis a D P i).comp (Placement.Linear.evaluate a D P i)).chain =
        (Placement.Linear.axis a D P i).chain.comp (Placement.Linear.evaluate a D P i).chain := by
      have e : ((Placement.Linear.axis a D P i).comp (Placement.Linear.evaluate a D P i)).linear =
          (Placement.Linear.axis a D P i).linear.comp (Placement.Linear.evaluate a D P i).linear :=
        AddMonoidHom.ext (fun _ => Model.Map.comp_linear _ _ _)
      unfold Model.Map.chain Assembly.ChainMap.comp
      congr
    rw [e,Assembly.ChainMap.comp_map,h,map_zero]

theorem joint_zero (low : Lower a D P (p+1)) {z : (family a D P).complex.H (p+1)}
    (hs : ∀ i, (Placement.Linear.evaluate a D P i).chain.map (p+1) z = 0)
    (ht : (comparison a D P).map (p+1) z = 0) : z = 0 := by
  let M := family a D P
  obtain ⟨y,rfl⟩ := M.complex.cls_surj _ z
  let v := M.extract (p+1) y.val
  have e : M.insert (p+1) v = y.val := Model.insert_extract (M.grade_le _ y.property.1)
  have hv : M.bd p v = 0 := by
    apply M.insert_injective p
    rw [Model.insert_bd,e,map_zero]
    exact y.property.2
  rw [Assembly.ChainMap.map_cls,Assembly.Complex.cls_zero] at ht
  obtain ⟨w,_,h⟩ := ht
  change Bar.diff _ w = evaluateAll y.val at h
  have h₀ : Bar.diff _ w = read (p+1) v := h.trans ((congrArg evaluateAll e.symm).trans
    (evaluate_insert v))
  obtain ⟨s,u,hu⟩ := cofinite_filling (v:=v) hv h₀
  apply masks_detect low (s : Set I)
  · exact finite_detect low hs s.finite_toSet
  rw [Assembly.ChainMap.map_cls,Assembly.Complex.cls_zero]
  refine ⟨M.clean (M.insert (p+2) u),Model.clean_block (Model.insert_block _),?_⟩
  change M.d _ = (Placement.Linear.mask a D P _).linear y.val
  have hu' : M.bd (p+1) u = chop s (p+1) v := hu
  rw [← Model.clean_d,← Model.insert_bd,hu',← mask_insert,e,← map_clean,Model.clean_grade y.property.1]

theorem joint_detection (low : Lower a D P (p+1)) {y z : (family a D P).complex.H (p+1)}
    (hs : ∀ i, (Placement.Linear.evaluate a D P i).chain.map (p+1) y = (Placement.Linear.evaluate a D P i).chain.map (p+1) z)
    (ht : (comparison a D P).map (p+1) y = (comparison a D P).map (p+1) z) : y = z := by
  apply sub_eq_zero.mp
  exact joint_zero low (fun i => by rw [map_sub,hs,sub_self]) (by rw [map_sub,ht,sub_self])

end HaefligerThurston.ThinArray

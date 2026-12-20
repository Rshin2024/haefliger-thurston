import HigherRealCEMaps
import KoszulFormula

/-!
# Graded transport of the Koszul reduction

The Koszul reduction is an ungraded statement for the direct sum of
chains. Projection to a single degree commutes with the comparison
map and shifts by one across the differential.
-/

noncomputable section
namespace HaefligerThurston.Pinned.CE
open Module ExteriorAlgebra Koszul MvPolynomial
open scoped TensorProduct

variable {A L N V W I : Type} [CommRing A] [LieRing L] [LieAlgebra A L]
    [LieRing N] [LieAlgebra A N] [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module A W] {i : ℕ}

section
variable [LieRingModule L V] [LieModule A L V] [LieRingModule N W] [LieModule A N W]

theorem via_reduction (f : L →ₗ[A] N) (g : V →ₗ[A] W) (r : N →ₗ[A] L) (s : W →ₗ[A] V)
    (hf : ∀ x, r (f x) = x) (hg : ∀ v, s (g v) = v)
    (hb : ∀ x y, f ⁅x,y⁆ = ⁅f x,f y⁆) (ha : ∀ x v, g ⁅x,v⁆ = ⁅f x,g v⁆)
    (reduce : ∀ x : Chains A N W, boundary x = 0 →
      ∃ y z, x - boundary y = change f g z)
    (small : cycles A L V i ≤ boundaries A L V i) :
    cycles A N W i ≤ boundaries A N W i := by
  intro x hx
  have hc : boundary x = 0 := hx.2
  obtain ⟨y,z,hz⟩ := reduce x hc
  have hcycle : boundary z = 0 := by
    rw [←recover_change f g r s hf hg (boundary z),change_boundary f g hb ha,
      ←hz,map_sub,hc,square,sub_zero,map_zero]
  have hp : boundary (project i z) = 0 := by
    cases i with
    | zero =>
      have hz' : ∀ v ∈ grade A L V 0, boundary v = 0 := by
        intro v hv
        induction hv using Submodule.span_induction with
        | mem _ hv =>
          obtain ⟨x,v,rfl⟩ := hv
          simpa [pure] using boundary_scalar (L:=L) (1:A) v
        | zero => exact map_zero _
        | add _ _ _ _ h k => rw [map_add,h,k,zero_add]
        | smul _ _ _ h => rw [map_smul,h,smul_zero]
      exact hz' _ (project_mem _ _)
    | succ j => rw [←project_boundary,hcycle,map_zero]
  obtain ⟨v,hv,hf'⟩ := small (show project i z ∈ cycles A L V i from ⟨project_mem _ _,hp⟩)
  have he := congrArg (project (A:=A) (L:=N) (V:=W) i) hz
  rw [map_sub,project_grade i hx.1,ite_eq_left rfl,project_boundary,←change_project,
    ←hf',change_boundary f g hb ha] at he
  refine ⟨change f g v + project (i+1) y,Submodule.add_mem _ (change_grade f g hv)
      (project_mem _ _),?_⟩
  rw [map_add,←he,sub_add_cancel]

end

abbrev Big (A I V : Type) [CommRing A] [AddCommGroup V] [Module A V] :=
  MvPolynomial I A ⊗[A] V

def includeCoeff (I : Type) : V →ₗ[A] Big A I V :=
  TensorProduct.mk A (MvPolynomial I A) V 1

def projectCoeff (I : Type) : Big A I V →ₗ[A] V :=
  (TensorProduct.lid A V).toLinearMap.comp
    (TensorProduct.map (aeval (R:=A) (0:I → A)).toLinearMap
      LinearMap.id)

lemma projectCoeff_include (v : V) :
    projectCoeff (A:=A) I (includeCoeff I v) = v := by
  change projectCoeff I ((1 : MvPolynomial I A) ⊗ₜ[A] v) = _
  rw [projectCoeff,LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,
    LinearEquiv.coe_coe,TensorProduct.lid_tmul]
  change aeval (0:I → A) (1 : MvPolynomial I A) • v = _
  rw [map_one,one_smul]

variable [DecidableEq I] [Fintype I] (C : Koszul.Coordinates A N I) (f : L →ₗ[A] N)

omit [Fintype I] in
lemma core_range (h : ∀ x, (∀ j, C.u j x = 0) → ∃ y, f y = x)
    {v : ExteriorAlgebra A N} (hv : v ∈ C.core) :
    ∃ u, ExteriorAlgebra.map f u = v := by
  induction hv using Submodule.span_induction with
  | mem _ h' =>
    obtain ⟨l,hl,rfl⟩ := h'
    induction l with
    | nil => exact ⟨1,map_one _⟩
    | cons x l ih =>
      obtain ⟨y,hy⟩ := h x (hl x (List.mem_cons_self ..))
      obtain ⟨u,hu⟩ := ih (fun z hz => hl z (List.mem_cons_of_mem x hz))
      exact ⟨ι A y * u,by rw [map_mul,map_apply_ι,hy,hu];rfl⟩
  | zero => exact ⟨0,map_zero _⟩
  | add _ _ _ _ h k =>
    obtain ⟨u,rfl⟩ := h
    obtain ⟨w,rfl⟩ := k
    exact ⟨u+w,map_add _ _ _⟩
  | smul a _ _ h =>
    obtain ⟨u,rfl⟩ := h
    exact ⟨a • u,map_smul _ _ _⟩

abbrev assemble : Koszul.Complex A N I V ≃ₗ[A] Chains A N (Big A I V) :=
  TensorProduct.assoc A _ _ _

omit [Fintype I] in
lemma bottom_range (h : ∀ x, (∀ j, C.u j x = 0) → ∃ y, f y = x)
    {z : Koszul.Complex A N I V} (hz : z ∈ C.bottom V) :
    ∃ u, change f (includeCoeff I) u = assemble z := by
  induction hz using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨v,hv,w,rfl⟩ := hx
    obtain ⟨u,hu⟩ := core_range C f h hv
    refine ⟨u ⊗ₜ[A] w,?_⟩
    rw [change,TensorProduct.map_tmul,AlgHom.toLinearMap_apply,hu,
      Koszul.entry,assemble,TensorProduct.assoc_tmul]
    rfl
  | zero => exact ⟨0,by rw [map_zero,map_zero]⟩
  | add _ _ _ _ h k =>
    obtain ⟨u,hu⟩ := h
    obtain ⟨w,hw⟩ := k
    exact ⟨u+w,by rw [map_add,map_add,hu,hw]⟩
  | smul a _ _ h =>
    obtain ⟨u,hu⟩ := h
    exact ⟨a • u,by rw [map_smul,map_smul,hu]⟩

variable [Algebra ℚ A] [LieRingModule N (Big A I V)] [LieModule A N (Big A I V)]

lemma reduce_formula (F : Koszul.Formula C V)
    (hd : ∀ w, assemble (F.d w) = boundary (assemble w))
    (h : ∀ x, (∀ j, C.u j x = 0) → ∃ y, f y = x)
    (x : Chains A N (Big A I V)) (hx : boundary x = 0) :
    ∃ y z, x - boundary y = change f (includeCoeff I) z := by
  let e : Koszul.Complex A N I V ≃ₗ[A] Chains A N (Big A I V) := assemble
  have hc : F.d (e.symm x) = 0 := by
    apply e.injective
    rw [map_zero,show e (F.d (e.symm x)) = boundary (e (e.symm x)) from hd _,e.apply_symm_apply,hx]
  obtain ⟨y,hy⟩ := F.reduction hc
  obtain ⟨z,hz⟩ := bottom_range C f h hy
  refine ⟨e y,z,hz.trans ?_ |>.symm⟩
  rw [map_sub,hd]
  exact congrArg (fun t => t - boundary (e y)) (e.apply_symm_apply x)

end HaefligerThurston.Pinned.CE

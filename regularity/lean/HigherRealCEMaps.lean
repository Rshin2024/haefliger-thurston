import HigherRealCEGrade
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Linear changes of CE words, homogeneous projection, and functoriality
for compatible Lie and module maps. -/
noncomputable section
namespace HaefligerThurston.Pinned.CE
open Module ExteriorAlgebra
open scoped TensorProduct

variable {A L N V W T : Type} [CommRing A] [LieRing L] [LieAlgebra A L]
    [LieRing N] [LieAlgebra A N] [AddCommGroup V] [Module A V]
    [AddCommGroup W] [Module A W] [AddCommGroup T] [Module A T] {i : ℕ}

lemma on_words {F G : Chains A L V →ₗ[A] T}
    (h : ∀ i (x : Fin i → L) v, F (pure A x v) = G (pure A x v)) : F = G := by
  apply TensorProduct.ext'
  intro u v
  let t := (TensorProduct.mk A (E A L) V).flip v
  have he : F.comp t = G.comp t := ExteriorAlgebra.lhom_ext fun j =>
    AlternatingMap.ext fun x => h j x v
  exact DFunLike.congr_fun he u

def project (i : ℕ) : End A (Chains A L V) :=
  TensorProduct.map (liftAlternating (fun j => if j=i then ιMulti A j else 0)) LinearMap.id

lemma project_pure (i : ℕ) {j : ℕ} (x : Fin j → L) (v : V) :
    project i (pure A x v) = if j=i then pure A x v else 0 := by
  rw [project,pure,TensorProduct.map_tmul,liftAlternating_apply_ιMulti,LinearMap.id_apply]
  split <;> simp

lemma project_grade (i : ℕ) {j : ℕ} {w : Chains A L V} (hw : w ∈ grade A L V j) :
    project i w = if j=i then w else 0 := by
  induction hw using Submodule.span_induction with
  | mem _ h => obtain ⟨x,v,rfl⟩ := h;exact project_pure _ _ _
  | zero => simp
  | add _ _ _ _ h k => rw [map_add,h,k];split <;> simp
  | smul r _ _ h => rw [map_smul,h];split <;> simp

lemma project_mem (i : ℕ) (w : Chains A L V) : project i w ∈ grade A L V i := by
  let P := grade A L V i
  have h : P.mkQ.comp (project i) = 0 := by
    apply on_words
    intro j x v
    rw [LinearMap.comp_apply,project_pure,LinearMap.zero_apply]
    split
    · rename_i e
      subst j
      exact (Submodule.Quotient.mk_eq_zero _).mpr (pure_mem x v)
    · exact map_zero _
  exact (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun h w)

def change (f : L →ₗ[A] N) (g : V →ₗ[A] W) : Chains A L V →ₗ[A] Chains A N W :=
  TensorProduct.map (ExteriorAlgebra.map f).toLinearMap g

lemma change_pure (f : L →ₗ[A] N) (g : V →ₗ[A] W) (x : Fin i → L) (v : V) :
    change f g (pure A x v) = pure A (f ∘ x) (g v) := by
  rw [change,pure,pure,TensorProduct.map_tmul,AlgHom.toLinearMap_apply,map_apply_ιMulti]

lemma change_grade (f : L →ₗ[A] N) (g : V →ₗ[A] W) {w : Chains A L V}
    (h : w ∈ grade A L V i) : change f g w ∈ grade A N W i := by
  induction h using Submodule.span_induction with
  | mem _ hx => obtain ⟨x,v,rfl⟩ := hx;rw [change_pure];exact pure_mem _ _
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
  | smul r _ _ h => rw [map_smul];exact Submodule.smul_mem _ r h

lemma change_project (f : L →ₗ[A] N) (g : V →ₗ[A] W) (i : ℕ) (w : Chains A L V) :
    change f g (project i w) = project i (change f g w) := by
  have h : (change f g).comp (project i) = (project i).comp (change f g) := by
    apply on_words
    intro j x v
    rw [LinearMap.comp_apply,LinearMap.comp_apply,change_pure,project_pure,project_pure]
    split <;> simp [change_pure]
  exact LinearMap.congr_fun h w

lemma recover_change (f : L →ₗ[A] N) (g : V →ₗ[A] W) (r : N →ₗ[A] L) (s : W →ₗ[A] V)
    (hf : ∀ x, r (f x) = x) (hg : ∀ v, s (g v) = v) (w : Chains A L V) :
    change r s (change f g w) = w := by
  have h : (change r s).comp (change f g) = LinearMap.id := by
    apply on_words
    intro j x v
    rw [LinearMap.comp_apply,change_pure,change_pure,hg,LinearMap.id_apply]
    exact congrArg (fun y => pure A y v) (funext fun a => hf (x a))
  exact LinearMap.congr_fun h w

variable [LieRingModule L V] [LieModule A L V]

lemma project_boundary (i : ℕ) (w : Chains A L V) :
    project i (boundary w) = boundary (project (i+1) w) := by
  have he : (project i).comp (boundary (A:=A) (L:=L) (V:=V)) =
      boundary.comp (project (i+1)) := by
    apply on_words
    intro j x v
    rw [LinearMap.comp_apply,LinearMap.comp_apply,project_pure]
    cases j with
    | zero =>
      have hz : boundary (pure A x v) = 0 := by
        simpa [pure] using boundary_scalar (L:=L) (1:A) v
      simp [hz]
    | succ j =>
      rw [project_grade i (boundary_pure_mem _ _)]
      by_cases h : j=i <;> simp [h]
  exact LinearMap.congr_fun he w

variable [LieRingModule N W] [LieModule A N W]

lemma change_boundary (f : L →ₗ[A] N) (g : V →ₗ[A] W)
    (hf : ∀ x y, f ⁅x,y⁆ = ⁅f x,f y⁆)
    (hg : ∀ x v, g ⁅x,v⁆ = ⁅f x,g v⁆) (w : Chains A L V) :
    change f g (boundary w) = boundary (change f g w) := by
  have ha (x : L) (u : E A L) :
      ExteriorAlgebra.map f (act x u) = act (f x) (ExteriorAlgebra.map f u) := by
    induction u using CliffordAlgebra.left_induction with
    | algebraMap r => rw [act_scalar,map_zero,AlgHom.commutes,act_scalar]
    | add _ _ h k => simp only [map_add,h,k]
    | ι_mul u y ih => simp only [act_cons,map_add,map_mul,map_apply_ι,hf,ih]
  have hd (x : L) (u : E A L) (v : V) :
      change f g (diag x (u ⊗ₜ[A] v)) =
        diag (f x) (change f g (u ⊗ₜ[A] v)) := by
    have hgv : g (action A x v) = action A (f x) (g v) := hg x v
    simp only [change,diag_tmul,map_add,TensorProduct.map_tmul,
      AlgHom.toLinearMap_apply,ha,hgv]
  have hi (x : L) (z : Chains A L V) :
      change f g (front x z) = front (f x) (change f g z) := by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add _ _ h k => simp only [map_add,h,k]
    | tmul u v => simp only [change,front_tmul,TensorProduct.map_tmul,
        AlgHom.toLinearMap_apply,map_mul,map_apply_ι]
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | tmul u v =>
    induction u using CliffordAlgebra.left_induction with
    | algebraMap r =>
      rw [boundary_scalar,map_zero,change,TensorProduct.map_tmul,
        AlgHom.toLinearMap_apply,AlgHom.commutes,boundary_scalar]
    | add _ _ h k => simp only [TensorProduct.add_tmul,map_add,h,k]
    | ι_mul u x ih =>
      rw [←front_tmul,cartan,map_sub,hd,hi,ih,hi,cartan]

end HaefligerThurston.Pinned.CE

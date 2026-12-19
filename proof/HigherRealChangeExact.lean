import HigherRealBaseChange

/-! Scalar extension on words spans all coefficient-valued chains and
commutes with their boundary, so exactness returns to the rational
current algebra without choosing a basis. -/

noncomputable section
namespace HaefligerThurston.Pinned.CE.Extension
open Module ExteriorAlgebra
open scoped TensorProduct

variable {A L N V : Type} [CommRing A] [Algebra ℚ A] [LieRing L] [LieAlgebra ℚ L]
    [LieRing N] [LieAlgebra A N] [Module ℚ N] [IsScalarTower ℚ A N]
    [AddCommGroup V] [Module A V] [Module ℚ V] [IsScalarTower ℚ A V]
    (f : L →ₗ[ℚ] N)

lemma push_front (x : L) (v : Chains ℚ L V) :
    push A f (front x v) = front (f x) (push A f v) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | tmul _ _ => rw [front_tmul,push_tmul,push_tmul,front_tmul,map_mul,pushE_ι]

lemma range_smul (c : A) {z : Chains A N V} (hz : z ∈ LinearMap.range (push A f)) :
    c • z ∈ LinearMap.range (push A f) := by
  obtain ⟨v,rfl⟩ := hz
  induction v using TensorProduct.induction_on with
  | zero => rw [map_zero,smul_zero];exact Submodule.zero_mem _
  | add _ _ h k => rw [map_add,smul_add];exact Submodule.add_mem _ h k
  | tmul u v =>
    refine ⟨u ⊗ₜ[ℚ] (c • v),?_⟩
    rw [push_tmul,push_tmul,←TensorProduct.smul_tmul,TensorProduct.smul_tmul']

lemma surjective (h : Submodule.span A (Set.range f) = ⊤) :
    Function.Surjective (push (V:=V) A f) := by
  have hi (x : N) (z : Chains A N V) (hz : z ∈ LinearMap.range (push A f)) :
      front x z ∈ LinearMap.range (push A f) := by
    have hx : x ∈ Submodule.span A (Set.range f) := by rw [h];exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x,rfl⟩ := h
      obtain ⟨v,rfl⟩ := hz
      exact ⟨front x v,push_front _ _ _⟩
    | zero =>
      have h0 : front (0:N) z = 0 :=
        add_eq_left.mp (by simpa only [zero_add] using (front_add 0 (0:N) z).symm)
      rw [h0];exact Submodule.zero_mem _
    | add _ _ _ _ h k => rw [front_add];exact Submodule.add_mem _ h k
    | smul r _ _ h => rw [front_smul];exact range_smul _ _ h
  intro z
  change z ∈ LinearMap.range (push A f)
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add _ _ h k => exact Submodule.add_mem _ h k
  | tmul u v =>
    induction u using CliffordAlgebra.left_induction with
    | algebraMap a =>
      refine ⟨(1:E ℚ L) ⊗ₜ[ℚ] (a • v),?_⟩
      rw [push_tmul,map_one,←TensorProduct.smul_tmul,Algebra.algebraMap_eq_smul_one]
    | add _ _ h k => rw [TensorProduct.add_tmul];exact Submodule.add_mem _ h k
    | ι_mul u x ih =>
      rw [←front_tmul]
      exact hi _ _ ih

lemma push_project (i : ℕ) (v : Chains ℚ L V) :
    push A f (project i v) = project i (push A f v) := by
  have h : (push (V:=V) A f).comp (project i) =
      ((project i).restrictScalars ℚ).comp (push A f) := by
    apply on_words
    intro j x v
    rw [LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.restrictScalars_apply,
      project_pure,push_pure,project_pure]
    split <;> simp [push_pure]
  exact LinearMap.congr_fun h v

lemma push_grade {i : ℕ} {v : Chains ℚ L V} (hv : v ∈ grade ℚ L V i) :
    push A f v ∈ grade A N V i := by
  have h := push_project (A:=A) f i v
  rw [project_grade i hv,ite_eq_left rfl] at h
  exact h.symm ▸ project_mem i (push A f v)

variable [LieRingModule N V] [LieModule A N V] [LieRingModule L V] [LieModule ℚ L V]

lemma push_boundary (hf : ∀ x y, f ⁅x,y⁆ = ⁅f x,f y⁆) (hv : ∀ x (v : V), ⁅f x,v⁆ = ⁅x,v⁆)
    (z : Chains ℚ L V) : push A f (boundary z) = boundary (push A f z) := by
  have ha (x : L) (u : E ℚ L) : pushE A f (act x u) = act (f x) (pushE A f u) := by
    induction u using CliffordAlgebra.left_induction with
    | algebraMap r =>
      rw [act_scalar,map_zero,AlgHom.commutes,
        IsScalarTower.algebraMap_apply ℚ A (E A N),act_scalar]
    | add _ _ h k => simp only [map_add,h,k]
    | ι_mul u y ih => simp only [act_cons,map_add,map_mul,pushE_ι,hf,ih]
  have hd (x : L) (u : E ℚ L) (v : V) :
      push A f (diag x (u ⊗ₜ[ℚ] v)) = diag (f x) (push A f (u ⊗ₜ[ℚ] v)) := by
    have hact : action A (f x) v = action ℚ x v := hv _ _
    rw [diag_tmul,map_add,push_tmul,push_tmul,push_tmul,diag_tmul,ha,hact]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | tmul u v =>
    induction u using CliffordAlgebra.left_induction with
    | algebraMap r =>
      rw [boundary_scalar,map_zero,push_tmul,AlgHom.commutes,
        IsScalarTower.algebraMap_apply ℚ A (E A N),boundary_scalar]
    | add _ _ h k => simp only [TensorProduct.add_tmul,map_add,h,k]
    | ι_mul u x ih =>
      rw [←front_tmul,cartan,map_sub,hd,push_front,ih,push_front,cartan]

theorem descend (r : N →ₗ[A] A ⊗[ℚ] L)
    (hr : ∀ x, r (f x) = (1:A) ⊗ₜ[ℚ] x) (span : Submodule.span A (Set.range f) = ⊤)
    (hf : ∀ x y, f ⁅x,y⁆ = ⁅f x,f y⁆) (hv : ∀ x (v : V), ⁅f x,v⁆ = ⁅x,v⁆)
    (i : ℕ) (large : cycles A N V i ≤ boundaries A N V i) :
    cycles ℚ L V i ≤ boundaries ℚ L V i := by
  intro v h
  have hz : push A f v ∈ cycles A N V i := by
    refine ⟨push_grade f h.1,?_⟩
    change boundary (push A f v) = 0
    rw [←push_boundary f hf hv,LinearMap.mem_ker.mp h.2,map_zero]
  obtain ⟨w,hw,e⟩ := large hz
  obtain ⟨u,rfl⟩ := surjective f span w
  refine ⟨project (i+1) u,project_mem _ _,injective f r hr ?_⟩
  rw [push_boundary f hf hv,push_project,project_grade _ hw,ite_eq_left rfl,e]

end HaefligerThurston.Pinned.CE.Extension

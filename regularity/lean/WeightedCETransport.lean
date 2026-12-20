import WeightedCETotal

/-!
# Transport of homogeneous CE homotopies

The maps used to identify a support subspace with a stand-alone Lie algebra
only need to preserve brackets on the relevant subspaces. Retractions may
therefore be arbitrary linear extensions.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open ExteriorAlgebra

variable {L M X Y : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [LieRing X] [LieAlgebra ℚ X] [LieRing Y] [LieAlgebra ℚ Y]
variable {I : Submodule ℚ L} {J : Submodule ℚ M} {p n : ℕ}
variable {f : L →ₗ[ℚ] M} {u : E L}

def LieOn (f : L →ₗ[ℚ] M) (I : Submodule ℚ L) := ∀ x ∈ I, ∀ y ∈ I, err f x y = 0

lemma LieOn.act_zero (h : LieOn f I) {x : L} (hx : x ∈ I) (hu : u ∈ W I p) :
    actErr f x u = 0 := by
  induction hu using W_induction with
  | scalar r => simp [actErr]
  | add _ _ _ _ _ ha hb => rw [actErr_add,ha,hb,add_zero]
  | cons _ y _ hy _ ih =>
    rw [actErr_cons,h x hx y hy,map_zero,zero_mul,ih,mul_zero,zero_add]

lemma LieOn.chain (h : LieOn f I) (hu : u ∈ W I p) :
    d (ExteriorAlgebra.map f u) = ExteriorAlgebra.map f (d u) := by
  suffices defect f u = 0 from sub_eq_zero.mp this
  induction hu using W_induction with
  | scalar r => simp [defect_apply]
  | add _ _ _ _ _ ha hb => rw [map_add,ha,hb,add_zero]
  | cons _ _ _ hx hz ih => rw [defect_cons,h.act_zero hx hz,ih,mul_zero,sub_zero]

lemma map_comp_on {g : M →ₗ[ℚ] L} (e : ∀ x ∈ I, g (f x) = x) (hu : u ∈ W I p) :
    ExteriorAlgebra.map g (ExteriorAlgebra.map f u) = u := by
  induction hu using W_induction with
  | scalar r => rw [AlgHom.commutes,AlgHom.commutes]
  | add _ _ _ _ _ ha hb => rw [map_add,map_add,ha,hb]
  | cons _ x _ hx _ ih => rw [map_mul,map_mul,map_apply_ι,map_apply_ι,e x hx,ih]

def ContractsOn (I J : Submodule ℚ L) (n : ℕ) (H : E L →ₗ[ℚ] E L) : Prop :=
  ∀ p : ℕ, 1 ≤ p → p ≤ n → ∀ u ∈ W I p, d (H u) + H (d u) = u ∧ H u ∈ W J (p+1)

def transport (f : L →ₗ[ℚ] M) (H : E M →ₗ[ℚ] E X) (g : X →ₗ[ℚ] Y) :=
  (ExteriorAlgebra.map g).toLinearMap ∘ₗ H ∘ₗ (ExteriorAlgebra.map f).toLinearMap

lemma transport_apply (f : L →ₗ[ℚ] M) (H : E M →ₗ[ℚ] E X) (g : X →ₗ[ℚ] Y) (u : E L) :
    transport f H g u = ExteriorAlgebra.map g (H (ExteriorAlgebra.map f u)) := rfl

theorem transport_homotopy {K : Submodule ℚ X} {A : Submodule ℚ L}
    {H : E M →ₗ[ℚ] E X} {t : M →ₗ[ℚ] X} {g : X →ₗ[ℚ] L}
    (hf : LieOn f I) (hg : LieOn g K)
    (hi : ∀ x ∈ I, f x ∈ J) (ho : ∀ y ∈ K, g y ∈ A)
    (e : ∀ x ∈ I, g (t (f x)) = x)
    (c : ∀ p : ℕ, 1 ≤ p → p ≤ n → ∀ z ∈ W J p,
      d (H z) + H (d z) = ExteriorAlgebra.map t z ∧ H z ∈ W K (p+1)) :
    ContractsOn I A n (transport f H g) := by
  intro p hp hpn u hu
  obtain ⟨he,hm⟩ := c p hp hpn _ (map_mem f hi hu)
  rw [transport_apply,transport_apply,hg.chain hm,← hf.chain hu,← map_add,he]
  refine ⟨?_,map_mem g ho hm⟩
  have eq : ExteriorAlgebra.map t (ExteriorAlgebra.map f u) =
      ExteriorAlgebra.map (t ∘ₗ f) u :=
    DFunLike.congr_fun (ExteriorAlgebra.map_comp_map f t) u
  rw [eq]
  exact map_comp_on (f := t ∘ₗ f) e hu

theorem ContractsOn.transport_back {K : Submodule ℚ M} {A : Submodule ℚ L}
    {H : E M →ₗ[ℚ] E M} {g : M →ₗ[ℚ] L}
    (c : ContractsOn J K n H)
    (hf : LieOn f I) (hg : LieOn g K)
    (hi : ∀ x ∈ I, f x ∈ J) (ho : ∀ y ∈ K, g y ∈ A)
    (e : ∀ x ∈ I, g (f x) = x) :
    ContractsOn I A n (transport f H g) := by
  refine transport_homotopy (t := LinearMap.id) hf hg hi ho e ?_
  intro p hp hpn u hu
  rw [ExteriorAlgebra.map_id,AlgHom.id_apply]
  exact c p hp hpn u hu

end
end HaefligerThurston.WeightedCE

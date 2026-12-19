import DiskHomology
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality

/-!
# The integral bar complex and its low-degree comparison maps

These maps are mathlib's maps on ordinary group homology for the
trivial integral representation. We keep the unnormalized chains.
In degree two we use the canonical embedding of homology into C₂/B₂.
-/

noncomputable section
namespace HaefligerThurston.Hopf
open Finsupp groupHomology CategoryTheory Local.Integral

variable {G H : Type} [Group G] [Group H]

abbrev Homology (G : Type) [Group G] (n : ℕ) := groupHomology (trivialRep G) n

def coeffId (f : G →* H) : trivialRep G ⟶ Rep.res f (trivialRep H) := 𝟙 _

/-- The induced map on Hₙ(−;ℤ), as a linear map. -/
abbrev induced (f : G →* H) (n : ℕ) : Homology G n →ₗ[ℤ] Homology H n :=
  (groupHomology.map (B := trivialRep H) f (coeffId f) n).hom

abbrev edge (x : G) : cycles₁ (trivialRep G) :=
  (cycles₁IsoOfIsTrivial (trivialRep G)).inv (single x (1 : ℤ))

lemma induced_edge (f : G →* H) (x : G) :
    induced f 1 (H1π (trivialRep G) (edge x)) = H1π (trivialRep H) (edge (f x)) := by
  rw [induced, H1π_comp_map_apply]
  congr 1
  apply Subtype.ext
  rw [coe_mapCycles₁]
  change chainsMap₁ (B := trivialRep H) f (coeffId f) (single x (1:ℤ)) = single (f x) (1:ℤ)
  simp [coeffId]
  rfl

/-- One class is sufficient for the first commutator factorization. -/
lemma image_mem_commutator (f : G →* H) (x : G)
    (h : induced f 1 (H1π (trivialRep G) (edge x)) = 0) : f x ∈ commutator H := by
  rw [induced_edge] at h
  have e := congrArg (H1ToTensorOfIsTrivial (trivialRep H)) h
  rw [edge, H1ToTensorOfIsTrivial_H1π_single, map_zero] at e
  have e' := congrArg (TensorProduct.rid ℤ (Additive (Abelianization H))) e
  rw [TensorProduct.rid_tmul, one_smul, map_zero] at e'
  rw [← Abelianization.ker_of]
  exact MonoidHom.mem_ker.mpr (show Abelianization.of (f x) = 1 from e')

/-- Linear maps on integer bar chains are determined by the simplices. -/
lemma by_basis {X M : Type} [AddCommGroup M] {u v : (X →₀ ℤ) →ₗ[ℤ] M}
    (h : ∀ x, u (single x 1) = v (single x 1)) : u = v := by
  apply lhom_ext
  intro x n
  have e : single x n = n • single x (1 : ℤ) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [e, map_smul, map_smul, h]

abbrev d₂ (G : Type) [Group G] : (G × G →₀ ℤ) →ₗ[ℤ] (G →₀ ℤ) :=
  (d₂₁ (trivialRep G)).hom

abbrev d₃ (G : Type) [Group G] : (G × G × G →₀ ℤ) →ₗ[ℤ] (G × G →₀ ℤ) :=
  (d₃₂ (trivialRep G)).hom

lemma d₂_gen (x y : G) :
    d₂ G (single (x,y) 1) = single y 1 - single (x*y) 1 + single x 1 := by
  rw [d₂, d₂₁_single, Rep.trivial_ρ_apply]

lemma d₃_gen (x y z : G) :
    d₃ G (single (x,y,z) 1) =
      single (y,z) 1 - single (x*y,z) 1 + single (x,y*z) 1 - single (x,y) 1 := by
  rw [d₃, d₃₂_single, Rep.trivial_ρ_apply]

lemma factors_through_Q {M : Type} [AddCommGroup M]
    (l : (G × G →₀ ℤ) →ₗ[ℤ] M)
    (h : ∀ x y z, l (single (x,y) 1) + l (single (x*y,z) 1) =
      l (single (y,z) 1) + l (single (x,y*z) 1)) :
    boundaries G ≤ LinearMap.ker l := by
  have e : l.comp (d₃ G) = 0 := by
    apply by_basis
    rintro ⟨x,y,z⟩
    rw [LinearMap.comp_apply, d₃_gen, map_sub, map_add, map_sub, LinearMap.zero_apply]
    rw [show l (single (x,y) 1) = _ from eq_sub_of_add_eq (h x y z)]
    abel
  rintro _ ⟨t,rfl⟩
  exact LinearMap.congr_fun e t

/-- The boundary descends from C₂ to C₂/B₂. -/
def boundary (G : Type) [Group G] : Coeff G →ₗ[ℤ] (G →₀ ℤ) :=
  (boundaries G).liftQ (d₂ G) (by
    rintro _ ⟨t,rfl⟩
    exact d₃₂_apply_mem_cycles₂ (A := trivialRep G) t)

@[simp] lemma boundary_q (z : G × G →₀ ℤ) : boundary G (q G z) = d₂ G z := rfl

lemma boundary_gen (x y : G) :
    boundary G (gen x y) = single y 1 - single (x*y) 1 + single x 1 :=
  d₂_gen x y

abbrev push₂ (f : G →* H) : (G × G →₀ ℤ) →ₗ[ℤ] (H × H →₀ ℤ) :=
  (chainsMap₂ (B := trivialRep H) f (coeffId f)).hom

lemma push₂_gen (f : G →* H) (x y : G) :
    push₂ f (single (x,y) 1) = single (f x,f y) 1 := by
  simp [push₂, coeffId]
  rfl

/-- Functoriality on C₂/B₂, including noninjective group maps. -/
def push (f : G →* H) : Coeff G →ₗ[ℤ] Coeff H :=
  (boundaries G).liftQ ((q H).comp (push₂ f)) (factors_through_Q _ (by
    intro x y z
    simp only [LinearMap.comp_apply, push₂_gen, map_mul]
    exact tetra _ _ _))

@[simp] lemma push_q (f : G →* H) (z : G × G →₀ ℤ) :
    push f (q G z) = q H (push₂ f z) := rfl

@[simp] lemma push_gen (f : G →* H) (x y : G) :
    push f (gen x y) = gen (f x) (f y) := by
  rw [gen, push_q, push₂_gen]
  rfl

abbrev Z₂ (G : Type) [Group G] := cycles₂ (trivialRep G)
abbrev class₂ (G : Type) [Group G] : Z₂ G →ₗ[ℤ] Homology G 2 := (H2π (trivialRep G)).hom

lemma has_cycle (a : Homology G 2) : ∃ z : Z₂ G, class₂ G z = a := by
  apply H2_induction_on (C := fun a => ∃ z : Z₂ G, class₂ G z = a) a
  exact fun z => ⟨z,rfl⟩

def inCoeff (a : Homology G 2) : Coeff G := q G (has_cycle a).choose.val

@[simp] lemma inCoeff_class (z : Z₂ G) : inCoeff (class₂ G z) = q G z.val :=
  (Submodule.Quotient.eq (boundaries G)).mpr
    ((H2π_eq_iff _ _).mp (has_cycle (class₂ G z)).choose_spec)

lemma inCoeff_injective : Function.Injective (inCoeff (G := G)) := by
  intro a b
  obtain ⟨x,rfl⟩ := has_cycle a
  obtain ⟨y,rfl⟩ := has_cycle b
  rw [inCoeff_class, inCoeff_class]
  exact fun h => (H2π_eq_iff _ _).mpr ((Submodule.Quotient.eq (boundaries G)).mp h)

/-- Canonical inclusion of integral H₂ into C₂/B₂. -/
def inclusion (G : Type) [Group G] : Homology G 2 →ₗ[ℤ] Coeff G where
  toFun := inCoeff
  map_add' a b := by
    obtain ⟨x,rfl⟩ := has_cycle a
    obtain ⟨y,rfl⟩ := has_cycle b
    rw [← map_add, inCoeff_class, inCoeff_class, inCoeff_class]
    exact map_add (q G) _ _
  map_smul' n a := by
    obtain ⟨x,rfl⟩ := has_cycle a
    rw [← (class₂ G).map_smul n x, inCoeff_class, inCoeff_class]
    exact map_smul (q G) n _

lemma inclusion_injective : Function.Injective (inclusion G) := inCoeff_injective

@[simp] lemma inclusion_class (z : Z₂ G) : inclusion G (class₂ G z) = q G z.val :=
  inCoeff_class z

lemma inclusion_range (a : Coeff G) :
    (∃ x, inclusion G x = a) ↔ boundary G a = 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨z,rfl⟩ := has_cycle x
    rw [inclusion_class, boundary_q]
    exact z.property
  · obtain ⟨z,hz⟩ := (boundaries G).mkQ_surjective a
    change q G z = a at hz
    subst a
    intro h
    exact ⟨class₂ G ⟨z,h⟩, inclusion_class _⟩

lemma natural (f : G →* H) (x : Homology G 2) :
    inclusion H (induced f 2 x) = push f (inclusion G x) := by
  obtain ⟨z,rfl⟩ := has_cycle x
  have e : induced f 2 (class₂ G z) =
      class₂ H (mapCycles₂ (B := trivialRep H) f (coeffId f) z) :=
    H2π_comp_map_apply f (coeffId f) z
  rw [e, inclusion_class, inclusion_class, push_q]
  rfl

end HaefligerThurston.Hopf

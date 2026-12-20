import HopfSeries
import HopfWords
import HopfRational

/-!
# From rational to integral vanishing without a spectral sequence

A dilation of G lifts to the canonical central extension. Its lifts of
homogeneous generators are powers modulo the central kernel. The lower
central series calculation consequently excludes torsion in H₂(G;ℤ).
-/

noncomputable section
namespace HaefligerThurston.Hopf
open Local Local.Integral Summation

variable {G H E : Type} [Group G] [Group H] [Group E] {n : ℕ}

namespace Dilation
open Subgroup

lemma preimage_generates (p : E →* G) (hp : Function.Surjective p)
    (S : Set G) (h1 : (1:G) ∈ S) (hs : closure S = ⊤) :
    closure (p ⁻¹' S) = ⊤ := by
  have hk : p.ker ≤ closure (p ⁻¹' S) := by
    intro x hx
    apply Subgroup.subset_closure
    change p x ∈ S
    rwa [MonoidHom.mem_ker.mp hx]
  rw [← Subgroup.comap_map_eq_self hk, MonoidHom.map_closure, Set.image_preimage_eq _ hp,
    hs, Subgroup.comap_top]

lemma lift_generates (C : Central E G) (D : G ≃* G) (T : E ≃* E)
    (ht : ∀ x, C.p (T x) = D (C.p x)) (hg : closure (powers D n) = ⊤) :
    closure (seed T n) = ⊤ := by
  have h1 : (1:G) ∈ powers D n := ⟨0, dvd_zero _, by simp⟩
  apply top_unique
  rw [← preimage_generates C.p C.onto _ h1 hg]
  apply Subgroup.closure_mono
  rintro x ⟨m,hm,he⟩
  refine ⟨m,hm,Subgroup.mem_center_iff.mpr ?_⟩
  intro y
  have e : C.p (T x / x^m) = 1 := by rw [map_div, ht, he, map_pow, div_eq_mul_inv, mul_inv_cancel]
  exact (C.central e y).symm.eq

lemma invert (D : G ≃* G) (p : Extension G) :
    extend D.symm.toMonoidHom (extend D.toMonoidHom p) = p := by
  obtain ⟨w,rfl⟩ := encode_surjective G p
  rw [← encode_map, ← encode_map, FreeGroup.map.comp]
  have e : (D.symm.toMonoidHom : G → G) ∘ D.toMonoidHom = id :=
    funext (fun x => D.symm_apply_apply x)
  rw [e, FreeGroup.map.id]

def lift (D : G ≃* G) : Extension G ≃* Extension G where
  toFun := extend D.toMonoidHom
  invFun := extend D.symm.toMonoidHom
  left_inv := invert D
  right_inv := invert D.symm
  map_mul' _ _ := map_mul _ _ _

lemma derived_power [Group.IsNilpotent G] (hg : Admits G) (hn : 0 < n)
    {w : Extension G} (hw : w ∈ _root_.commutator (Extension G)) (ht : w^n = 1) :
    w = 1 := by
  let C := (universal G).extension
  have hc : C.p.ker ≤ Subgroup.center (Extension G) :=
    fun _ h => Subgroup.mem_center_iff.mpr (fun y => (C.central h y).symm.eq)
  have : Group.IsNilpotent (Extension G) := Subgroup.isNilpotent_of_ker_le_center C.p hc
  obtain ⟨D,hD⟩ := hg n hn
  exact torsion_derived (lift D) (lift_generates C D (lift D) (fun _ => rfl) hD) hw ht

/-- No integral torsion in degree two for nilpotent groups admitting
the specified generator dilations. -/
theorem h₂_torsion_free [Group.IsNilpotent G] (hg : Admits G)
    {a : Homology G 2} (hn : 0 < n) (h : n • a = 0) : a = 0 := by
  obtain ⟨w,hw⟩ := wordClass_surjective G (Multiplicative.ofAdd a)
  have hv : wordClass G (w^n) = 1 := by
    rw [map_pow, hw, ← ofAdd_nsmul, h, ofAdd_zero]
  have ht := (wordClass_one _).mp hv
  rw [← encode_ker, MonoidHom.mem_ker, Subgroup.coe_pow, map_pow] at ht
  have hc := preserves_commutator (encode G) w.property.2
  have he := derived_power hg hn hc ht
  have hu : w.val ∈ denom G := by rw [← encode_ker, MonoidHom.mem_ker, he]
  have e := (wordClass_one w).mpr hu
  rw [hw] at e
  exact e

theorem integral_one (f : G →* H) (hh : Admits H) (h : rationalMap f 1 = 0) :
    induced f 1 = 0 := by
  rw [induced_one_zero_iff]
  intro x
  obtain ⟨n,hn,he⟩ := torsion_one f h x
  obtain ⟨D,hD⟩ := hh n hn
  rw [← commutator_iff, ← Abelianization.ker_of, MonoidHom.mem_ker]
  exact torsion_abelianization D hD (f x) he

theorem integral_two [Group.IsNilpotent H] (f : G →* H) (hh : Admits H)
    (h : rationalMap f 2 = 0) : induced f 2 = 0 := by
  apply LinearMap.ext
  intro a
  obtain ⟨n,hn,he⟩ := torsion_two f h a
  exact h₂_torsion_free hh hn he

end Dilation
end HaefligerThurston.Hopf

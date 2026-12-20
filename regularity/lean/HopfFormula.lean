import HopfKernel

/-!
# The natural integral Hopf formula for F(G) → G

The numerator is R ∩ [F,F]. We prove the isomorphism with H₂ and
identify its value on every representative. The naturality statement
uses the actual map of mathlib's group homology functor.
-/

noncomputable section
namespace HaefligerThurston.Hopf
open Local Local.Integral

variable {G H : Type} [Group G] [Group H]

lemma represented (w : numer G) :
    ∃ a : Homology G 2, inclusion G a = (encode G w.val).z :=
  (inclusion_range _).mpr ((boundary_encode w.property.1).mpr w.property.2)

/-- The class of a free relation with vanishing exponent sums. -/
def wordClass (G : Type) [Group G] : numer G →* Multiplicative (Homology G 2) where
  toFun w := Multiplicative.ofAdd (represented w).choose
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply inclusion_injective
    rw [toAdd_ofAdd, (represented _).choose_spec, toAdd_one, map_zero, Subgroup.coe_one,
      map_one, Point.one_z]
  map_mul' u v := by
    apply Multiplicative.toAdd.injective
    apply inclusion_injective
    rw [toAdd_mul, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, map_add,
      (represented _).choose_spec, (represented _).choose_spec, (represented _).choose_spec,
      Subgroup.coe_mul, map_mul, Point.mul_z, encode_x, show FreeGroup.prod u.val = 1 from
        u.property.1, Cocycle.left, add_zero]

@[simp] lemma read_wordClass (w : numer G) :
    inclusion G (wordClass G w).toAdd = (encode G w.val).z :=
  (represented w).choose_spec

theorem wordClass_surjective (G : Type) [Group G] : Function.Surjective (wordClass G) := by
  intro a
  let p : Extension G := ⟨inclusion G a.toAdd,1⟩
  obtain ⟨w,hw⟩ := encode_surjective G p
  have hp : FreeGroup.prod w = 1 := by rw [← encode_x, hw]
  have hc : w ∈ commutator (FreeGroup G) := by
    rw [← boundary_encode hp, hw]
    exact (inclusion_range _).mp ⟨a.toAdd,rfl⟩
  refine ⟨⟨w,hp,hc⟩, ?_⟩
  apply Multiplicative.toAdd.injective
  apply inclusion_injective
  rw [read_wordClass]
  exact congrArg Point.z hw

lemma wordClass_one (w : numer G) : wordClass G w = 1 ↔ w.val ∈ denom G := by
  rw [← encode_ker, MonoidHom.mem_ker, ← Multiplicative.toAdd.injective.eq_iff,
    ← inclusion_injective.eq_iff, read_wordClass, toAdd_one, map_zero]
  constructor
  · intro h
    apply Point.eq h
    rw [encode_x]
    exact w.property.1
  · intro h
    rw [h, Point.one_z]

abbrev denominator (G : Type) [Group G] := (denom G).subgroupOf (numer G)

theorem wordClass_ker (G : Type) [Group G] : (wordClass G).ker = denominator G := by
  ext w
  exact wordClass_one w

abbrev Multiplier (G : Type) [Group G] := numer G ⧸ denominator G

/-- Hopf's formula as a group isomorphism for the canonical presentation. -/
def formula (G : Type) [Group G] : Multiplier G ≃* Multiplicative (Homology G 2) :=
  (QuotientGroup.quotientMulEquivOfEq (wordClass_ker G).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (wordClass G) (wordClass_surjective G))

@[simp] lemma formula_mk (w : numer G) :
    formula G (QuotientGroup.mk' (denominator G) w) = wordClass G w := rfl

lemma preserves_commutator (f : G →* H) {x : G} (hx : x ∈ commutator G) :
    f x ∈ commutator H := by
  rw [← Abelianization.ker_of]
  exact Abelianization.commutator_subset_ker (Abelianization.of.comp f) hx

def mapNumer (f : G →* H) : numer G →* numer H where
  toFun w := ⟨FreeGroup.map f w.val, by
    refine ⟨?_, preserves_commutator (FreeGroup.map f) w.property.2⟩
    change FreeGroup.prod (FreeGroup.map f _) = 1
    rw [eval_map, show FreeGroup.prod w.val = 1 from w.property.1, map_one]⟩
  map_one' := Subtype.ext (map_one (FreeGroup.map f))
  map_mul' _ _ := Subtype.ext (map_mul (FreeGroup.map f) _ _)

@[simp] lemma mapNumer_val (f : G →* H) (w : numer G) :
    (mapNumer f w).val = FreeGroup.map f w.val := rfl

lemma wordClass_natural (f : G →* H) (w : numer G) :
    (wordClass H (mapNumer f w)).toAdd = induced f 2 (wordClass G w).toAdd := by
  apply inclusion_injective
  rw [natural, read_wordClass, read_wordClass, mapNumer_val, encode_map]
  rfl

lemma map_denominator (f : G →* H) : denominator G ≤ (denominator H).comap (mapNumer f) := by
  intro w hw
  have h : wordClass G w = 1 := (wordClass_one _).mpr hw
  apply (wordClass_one (mapNumer f w)).mp
  apply Multiplicative.toAdd.injective
  rw [wordClass_natural, h, toAdd_one, map_zero, toAdd_one]

/-- Map of presentation quotients induced by applying f to each free symbol. -/
def mapMultiplier (f : G →* H) : Multiplier G →* Multiplier H :=
  QuotientGroup.map _ _ (mapNumer f) (map_denominator f)

theorem formula_natural (f : G →* H) (w : Multiplier G) :
    (formula H (mapMultiplier f w)).toAdd = induced f 2 (formula G w).toAdd := by
  refine QuotientGroup.induction_on w ?_
  intro u
  exact wordClass_natural f u

/-- Only the class of the chosen word needs to vanish. -/
theorem relator_test (f : G →* H) (w : numer G) :
    FreeGroup.map f w.val ∈ denom H ↔ induced f 2 (wordClass G w).toAdd = 0 := by
  rw [← wordClass_natural, ← mapNumer_val, ← wordClass_one]
  exact Multiplicative.toAdd.injective.eq_iff.symm

theorem induced_two_zero_iff (f : G →* H) :
    induced f 2 = 0 ↔ ∀ w : numer G, FreeGroup.map f w.val ∈ denom H := by
  simp only [relator_test]
  constructor
  · intro h w
    rw [h, LinearMap.zero_apply]
  · intro h
    apply LinearMap.ext
    intro a
    obtain ⟨w,hw⟩ := wordClass_surjective G (Multiplicative.ofAdd a)
    have e := h w
    rw [hw, toAdd_ofAdd] at e
    exact e

end HaefligerThurston.Hopf

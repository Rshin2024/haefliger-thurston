import HopfBar

/-!
# A concrete central extension for the canonical free presentation

The normalized cocycle of `DiskHomology` takes its values in C₂/B₂.
Lift a letter x with central coordinate [1|1]. This convention gives
[x|y] exactly for the lifted relation x y (xy)⁻¹.
-/

noncomputable section
namespace HaefligerThurston.Hopf
open Finsupp Local Local.Integral
open scoped commutatorElement

variable {G H : Type} [Group G] [Group H]

abbrev rels (G : Type) [Group G] : Subgroup (FreeGroup G) := FreeGroup.prod.ker
abbrev denom (G : Type) [Group G] : Subgroup (FreeGroup G) := ⁅(⊤ : Subgroup (FreeGroup G)), rels G⁆
abbrev numer (G : Type) [Group G] : Subgroup (FreeGroup G) :=
  rels G ⊓ commutator (FreeGroup G)

lemma denom_le (G : Type) [Group G] : denom G ≤ numer G :=
  le_inf (Subgroup.commutator_le_right _ _) (Subgroup.commutator_mono le_rfl le_top)

@[simp] lemma eval_map (f : G →* H) (w : FreeGroup G) :
    FreeGroup.prod (FreeGroup.map f w) = f (FreeGroup.prod w) := by
  have e : FreeGroup.prod.comp (FreeGroup.map f) = f.comp FreeGroup.prod := by
    apply FreeGroup.ext_hom
    intro x
    simp
  exact DFunLike.congr_fun e w

def triangle (x y : G) := FreeGroup.of x * FreeGroup.of y * (FreeGroup.of (x*y))⁻¹

@[simp] lemma triangle_eval (x y : G) : FreeGroup.prod (triangle x y) = 1 := by
  simp [triangle]

abbrev Extension (G : Type) [Group G] := Point (universal G)
def letter (x : G) : Extension G := ⟨gen 1 1,x⟩
def encode (G : Type) [Group G] : FreeGroup G →* Extension G := FreeGroup.lift letter

@[simp] lemma encode_of (x : G) : encode G (FreeGroup.of x) = letter x := FreeGroup.lift_apply_of

@[simp] lemma encode_x (w : FreeGroup G) : (encode G w).x = FreeGroup.prod w := by
  have e : (universal G).extension.p.comp (encode G) = FreeGroup.prod := by
    apply FreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply, encode_of, FreeGroup.prod.of]
    rfl
  exact DFunLike.congr_fun e w

lemma denom_ker (G : Type) [Group G] : denom G ≤ (encode G).ker := by
  apply Subgroup.commutator_le.mpr
  intro x _ y hy
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
  apply Commute.symm
  apply (universal G).extension.central
  change (encode G y).x = 1
  rw [encode_x]
  exact hy

def extend (f : G →* H) : Extension G →* Extension H where
  toFun p := ⟨push f p.z, f p.x⟩
  map_one' := by apply Point.eq <;> simp
  map_mul' p r := by
    apply Point.eq
    · rw [Point.mul_z, Point.mul_z]
      simp [universal]
    · simp

@[simp] lemma encode_map (f : G →* H) (w : FreeGroup G) :
    encode H (FreeGroup.map f w) = extend f (encode G w) := by
  have e : (encode H).comp (FreeGroup.map f) = (extend f).comp (encode G) := by
    apply FreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.map.of, encode_of, encode_of]
    apply Point.eq
    · change gen 1 1 = push f (gen 1 1)
      rw [push_gen, map_one]
    · rfl
  exact DFunLike.congr_fun e w

def centralPoint (G : Type) [Group G] : Multiplicative (Coeff G) →* Extension G where
  toFun a := ⟨a.toAdd,1⟩
  map_one' := rfl
  map_mul' a b := by
    apply Point.eq
    · change (a*b).toAdd = a.toAdd + b.toAdd + (universal G).c 1 1
      rw [toAdd_mul, Cocycle.left, add_zero]
    · exact (one_mul _).symm

lemma encode_triangle (x y : G) :
    encode G (triangle x y) = centralPoint G (Multiplicative.ofAdd (gen x y)) := by
  rw [triangle, map_mul, map_mul, map_inv, encode_of, encode_of, encode_of,
    mul_inv_eq_iff_eq_mul]
  apply Point.eq
  · change gen (1:G) 1 + gen 1 1 + (gen x y - gen 1 1) =
      gen x y + gen 1 1 + (universal G).c 1 (x*y)
    rw [Cocycle.left]
    abel
  · exact (one_mul _).symm

lemma central_in_range (a : Coeff G) :
    centralPoint G (Multiplicative.ofAdd a) ∈ (encode G).range := by
  obtain ⟨z,hz⟩ := (boundaries G).mkQ_surjective a
  change q G z = a at hz
  subst a
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv =>
    rw [map_add, ofAdd_add, map_mul]
    exact Subgroup.mul_mem _ hu hv
  | single xy n =>
    obtain ⟨x,y⟩ := xy
    have h : centralPoint G (Multiplicative.ofAdd (q G (single (x,y) 1))) ∈ (encode G).range :=
      ⟨triangle x y, encode_triangle x y⟩
    have e : single (x,y) n = n • single (x,y) (1:ℤ) := by
      rw [smul_single, smul_eq_mul, mul_one]
    rw [e, map_zsmul, ofAdd_zsmul, map_zpow]
    exact Subgroup.zpow_mem _ h n

lemma encode_surjective (G : Type) [Group G] : Function.Surjective (encode G) := by
  intro p
  obtain ⟨v,hv⟩ := central_in_range (p.z - gen (1:G) 1)
  refine ⟨v * FreeGroup.of p.x, ?_⟩
  rw [map_mul, hv, encode_of]
  apply Point.eq
  · change p.z - gen (1:G) 1 + gen 1 1 + (universal G).c 1 p.x = p.z
    rw [Cocycle.left, add_zero, sub_add_cancel]
  · exact one_mul _

/-- The exponent sum of an element of the lifted presentation.
Over x = 1 this is simply the bar boundary of the central coordinate. -/
def degree (G : Type) [Group G] : Extension G →* Multiplicative (G →₀ ℤ) where
  toFun p := Multiplicative.ofAdd (boundary G p.z + single p.x 1 - single 1 1)
  map_one' := by simp
  map_mul' p r := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd, Point.mul_z, Point.mul_x,
      universal, map_add, map_sub, boundary_gen, one_mul]
    abel

lemma degree_letter (x : G) :
    degree G (letter x) = Multiplicative.ofAdd (single x 1) := by
  change Multiplicative.ofAdd (boundary G (gen 1 1) + single x 1 - single 1 1) = _
  rw [boundary_gen, one_mul]
  congr 1
  abel

lemma degree_commutator (w : FreeGroup G) :
    degree G (encode G w) = 1 ↔ w ∈ commutator (FreeGroup G) := by
  let l : (G →₀ ℤ) →ₗ[ℤ] Additive (Abelianization (FreeGroup G)) :=
    linearCombination ℤ (fun x => Additive.ofMul (Abelianization.of (FreeGroup.of x)))
  let h := AddMonoidHom.toMultiplicativeLeft l.toAddMonoidHom
  have e : h.comp ((degree G).comp (encode G)) = Abelianization.of := by
    apply FreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, encode_of, degree_letter]
    change (l (single x 1)).toMul = _
    simp [l]
  constructor
  · intro hw
    rw [← Abelianization.ker_of, MonoidHom.mem_ker, ← e, MonoidHom.comp_apply,
      MonoidHom.comp_apply, hw, map_one]
  · exact fun hw => Abelianization.commutator_subset_ker ((degree G).comp (encode G)) hw

lemma boundary_encode {w : FreeGroup G} (hw : FreeGroup.prod w = 1) :
    boundary G (encode G w).z = 0 ↔ w ∈ commutator (FreeGroup G) := by
  rw [← degree_commutator]
  change _ ↔ Multiplicative.ofAdd (boundary G (encode G w).z +
    single (encode G w).x 1 - single 1 1) = 1
  rw [encode_x, hw, add_sub_cancel_right]
  exact Iff.rfl

end HaefligerThurston.Hopf

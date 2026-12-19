import HopfExtension

/-!
# Exact kernel of the free lift

Modulo [F,R] each triangle is central. Their tetrahedral relation
therefore gives a linear map on integral bar chains modulo boundaries.
It recovers every free letter from the universal extension.
-/

noncomputable section
namespace HaefligerThurston.Hopf
open Finsupp Local Local.Integral
open scoped commutatorElement IsMulCommutative

variable {G : Type} [Group G]

abbrev Presentation (G : Type) [Group G] := FreeGroup G ⧸ denom G
abbrev proj (G : Type) [Group G] : FreeGroup G →* Presentation G := QuotientGroup.mk' (denom G)

lemma proj_eq_one (w : FreeGroup G) : proj G w = 1 ↔ w ∈ denom G :=
  QuotientGroup.eq_one_iff w

lemma proj_central {w : FreeGroup G} (hw : FreeGroup.prod w = 1) :
    proj G w ∈ Subgroup.center (Presentation G) := by
  rw [Subgroup.mem_center_iff]
  intro x
  refine QuotientGroup.induction_on x ?_
  intro u
  change proj G u * proj G w = proj G w * proj G u
  rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement, proj_eq_one]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (show w ∈ rels G from hw)

abbrev Centre (G : Type) [Group G] := Additive (Subgroup.center (Presentation G))

def tri (x y : G) : Centre G :=
  Additive.ofMul ⟨proj G (triangle x y), proj_central (triangle_eval x y)⟩

lemma tri_tetra (x y z : G) : tri x y + tri (x*y) z = tri y z + tri x (y*z) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change proj G (triangle x y) * proj G (triangle (x*y) z) =
    proj G (triangle y z) * proj G (triangle x (y*z))
  have c := Subgroup.mem_center_iff.mp (proj_central (triangle_eval y z)) (proj G (FreeGroup.of x))
  conv_rhs =>
    rhs
    rw [triangle, map_mul, map_mul]
  rw [← mul_assoc (proj G (triangle y z)),
    ← mul_assoc (proj G (triangle y z)), ← c]
  simp only [triangle, map_mul, map_inv, mul_assoc x y z]
  group

def triangles (G : Type) [Group G] : (G × G →₀ ℤ) →ₗ[ℤ] Centre G :=
  linearCombination ℤ (fun xy => tri xy.1 xy.2)

@[simp] lemma triangles_gen (x y : G) : triangles G (single (x,y) 1) = tri x y := by
  simp [triangles]

def triangleClass (G : Type) [Group G] : Coeff G →ₗ[ℤ] Centre G :=
  (boundaries G).liftQ (triangles G) (factors_through_Q _ (by
    intro x y z
    simp only [triangles_gen]
    exact tri_tetra x y z))

def recover (a : Coeff G) : Presentation G := (triangleClass G a).toMul.val

@[simp] lemma recover_zero : recover (0 : Coeff G) = 1 := by
  rw [recover, map_zero]
  rfl

lemma recover_add (a b : Coeff G) : recover (a+b) = recover a * recover b := by
  rw [recover, map_add]
  rfl

lemma recover_central (a : Coeff G) (w : Presentation G) :
    w * recover a = recover a * w :=
  Subgroup.mem_center_iff.mp (triangleClass G a).toMul.property w

lemma recover_gen (x y : G) : recover (gen x y) = proj G (triangle x y) := by
  change (triangles G (single (x,y) 1)).toMul.val = _
  rw [triangles_gen]
  rfl

def symbol (x : G) := proj G (FreeGroup.of x)

lemma symbol_mul (x y : G) : symbol x * symbol y = recover (gen x y) * symbol (x*y) := by
  rw [recover_gen, triangle, map_mul, map_mul, map_inv, symbol, symbol, symbol, inv_mul_cancel_right]

/-- Inverse to the free lift after centralizing the relations. -/
def decode (G : Type) [Group G] : Extension G →* Presentation G where
  toFun p := recover (p.z - gen 1 1) * symbol p.x
  map_one' := by
    have e : symbol (1:G) = recover (gen 1 1) := by
      have h := symbol_mul (1:G) 1
      rw [one_mul] at h
      exact mul_right_cancel h
    rw [Point.one_z, Point.one_x, e, ← recover_add, sub_add_cancel, recover_zero]
  map_mul' p r := by
    rw [Point.mul_z, Point.mul_x]
    have e : p.z + r.z + (universal G).c p.x r.x - gen 1 1 =
        (p.z - gen 1 1) + (r.z - gen 1 1) + gen p.x r.x := by
      simp only [universal]
      abel
    rw [e, recover_add, recover_add, mul_assoc _ (recover (gen p.x r.x)), ← symbol_mul]
    rw [mul_assoc (recover (p.z - gen 1 1)) (symbol p.x), ← mul_assoc (symbol p.x),
      recover_central _ (symbol p.x)]
    group

@[simp] lemma decode_encode (w : FreeGroup G) : decode G (encode G w) = proj G w := by
  have e : (decode G).comp (encode G) = proj G := by
    apply FreeGroup.ext_hom
    intro x
    rw [MonoidHom.comp_apply, encode_of]
    change recover (gen (1:G) 1 - gen 1 1) * symbol x = symbol x
    rw [sub_self, recover_zero, one_mul]
  exact DFunLike.congr_fun e w

/-- No relations beyond [F,R] are lost on passing to the extension. -/
theorem encode_ker (G : Type) [Group G] : (encode G).ker = denom G := by
  refine le_antisymm ?_ (denom_ker G)
  intro w hw
  rw [← proj_eq_one, ← decode_encode, MonoidHom.mem_ker.mp hw, map_one]

def extensionEquiv (G : Type) [Group G] : Presentation G ≃* Extension G :=
  (QuotientGroup.quotientMulEquivOfEq (encode_ker G).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (encode G) (encode_surjective G))

@[simp] lemma extensionEquiv_proj (w : FreeGroup G) :
    extensionEquiv G (proj G w) = encode G w := rfl

end HaefligerThurston.Hopf

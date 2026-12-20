import HopfCE

/-!
# Clearing denominators in degrees one and two

A rational bar filling of an integral cycle supplies a positive multiple
that bounds integrally. These statements do not require finite generation.
-/

noncomputable section
namespace HaefligerThurston.Hopf
open Finsupp groupHomology Local.Integral

variable {X G H : Type} [Group G] [Group H]

def rationalize (X : Type) : (X →₀ ℤ) →+ X →₀ ℚ :=
  mapRange.addMonoidHom (Int.castAddHom ℚ)

lemma rationalize_injective : Function.Injective (rationalize X) :=
  mapRange_injective (Int.castAddHom ℚ) (map_zero _) Int.cast_injective

@[simp] lemma rationalize_single (x : X) (n : ℤ) :
    rationalize X (single x n) = single x (n : ℚ) := mapRange_single (hf := map_zero (Int.castAddHom ℚ))

lemma clear_denominators (z : X →₀ ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∃ w : X →₀ ℤ, rationalize X w = n • z := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨1, by decide, 0, by simp⟩
  | add x y hx hy =>
    obtain ⟨n,hn,v,hv⟩ := hx
    obtain ⟨m,hm,w,hw⟩ := hy
    refine ⟨m*n,Nat.mul_pos hm hn,m • v + n • w,?_⟩
    rw [map_add, map_nsmul, map_nsmul, hv, hw, smul_add,
      ← mul_smul, ← mul_smul, Nat.mul_comm n m]
  | single i c =>
    refine ⟨c.den,c.den_pos,single i c.num,?_⟩
    rw [rationalize_single, smul_single, nsmul_eq_mul, c.den_mul_eq_num]

abbrev rd₂ (G : Type) [Group G] : (G × G →₀ ℚ) →ₗ[ℚ] (G →₀ ℚ) :=
  (d₂₁ (rationalRep G)).hom

abbrev rd₃ (G : Type) [Group G] : (G × G × G →₀ ℚ) →ₗ[ℚ] (G × G →₀ ℚ) :=
  (d₃₂ (rationalRep G)).hom

lemma rationalize_d₂ (z : G × G →₀ ℤ) :
    rationalize G (d₂ G z) = rd₂ G (rationalize _ z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single xy n =>
    obtain ⟨x,y⟩ := xy
    rw [d₂, d₂₁_single, Rep.trivial_ρ_apply, rationalize_single, rd₂, d₂₁_single,
      Rep.trivial_ρ_apply]
    simp only [map_add,map_sub,rationalize_single]

lemma rationalize_d₃ (z : G × G × G →₀ ℤ) :
    rationalize (G × G) (d₃ G z) = rd₃ G (rationalize _ z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single xyz n =>
    obtain ⟨x,y,z⟩ := xyz
    rw [d₃, d₃₂_single, Rep.trivial_ρ_apply, rationalize_single, rd₃, d₃₂_single,
      Rep.trivial_ρ_apply]
    simp only [map_add,map_sub,rationalize_single]

abbrev ratPush₂ (f : G →* H) : (G × G →₀ ℚ) →ₗ[ℚ] (H × H →₀ ℚ) :=
  (chainsMap₂ (B := rationalRep H) f (ratId f)).hom

lemma rationalize_push₂ (f : G →* H) (z : G × G →₀ ℤ) :
    rationalize _ (push₂ f z) = ratPush₂ f (rationalize _ z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add,hx,hy]
  | single xy n =>
    obtain ⟨x,y⟩ := xy
    simp [push₂, ratPush₂, coeffId, ratId]
    rfl

/-- A rational zero map forces every integral degree-one image
to have finite order in the abelianization. -/
theorem torsion_one (f : G →* H) (h : rationalMap f 1 = 0) (x : G) :
    ∃ n : ℕ, 0 < n ∧ (Abelianization.of (f x))^n = 1 := by
  let v := (cycles₁IsoOfIsTrivial (rationalRep G)).inv (single x (1:ℚ))
  have e : rationalMap f 1 (H1π (rationalRep G) v) = 0 := by
    rw [h,LinearMap.zero_apply]
  rw [rationalMap, H1π_comp_map_apply, H1π_eq_zero_iff] at e
  obtain ⟨y,hy⟩ := e
  have ey : rd₂ H y = single (f x) 1 := by
    rw [coe_mapCycles₁] at hy
    refine hy.trans ?_
    change chainsMap₁ (B := rationalRep H) f (ratId f) (single x (1:ℚ)) = _
    simp [ratId]
    rfl
  obtain ⟨n,hn,w,hw⟩ := clear_denominators y
  have dz : d₂ H w = n • single (f x) 1 := by
    apply rationalize_injective
    rw [rationalize_d₂, hw, map_nsmul, ey, map_nsmul, rationalize_single, Int.cast_one]
  let l := linearCombination ℤ (fun y : H => Additive.ofMul (Abelianization.of y))
  have hl : l.comp (d₂ H) = 0 := by
    apply by_basis
    rintro ⟨u,v⟩
    rw [LinearMap.comp_apply, d₂_gen, map_add, map_sub]
    simp only [l,linearCombination_single,one_smul,map_mul,ofMul_mul,LinearMap.zero_apply]
    abel
  have k : l (d₂ H w) = 0 := LinearMap.congr_fun hl w
  rw [dz, map_nsmul] at k
  simp only [l,linearCombination_single,one_smul,← ofMul_pow] at k
  exact ⟨n,hn,k⟩

def rationalCycle (z : Z₂ G) : cycles₂ (rationalRep G) :=
  ⟨rationalize _ z.val, by
    change rd₂ G _ = 0
    rw [← rationalize_d₂, show d₂ G z.val = 0 from z.property, map_zero]⟩

/-- Every integral degree-two image class is torsion under a rational
zero map. The multiple depends only on one finite filling. -/
theorem torsion_two (f : G →* H) (h : rationalMap f 2 = 0) (x : Homology G 2) :
    ∃ n : ℕ, 0 < n ∧ n • induced f 2 x = 0 := by
  obtain ⟨z,rfl⟩ := has_cycle x
  have e : rationalMap f 2 (H2π (rationalRep G) (rationalCycle z)) = 0 := by
    rw [h, LinearMap.zero_apply]
  rw [rationalMap, H2π_comp_map_apply, H2π_eq_zero_iff] at e
  obtain ⟨y,hy⟩ := e
  have ey : rd₃ H y = rationalize _ (push₂ f z.val) := by
    rw [rationalize_push₂]
    exact hy
  obtain ⟨n,hn,w,hw⟩ := clear_denominators y
  have dz : d₃ H w = n • push₂ f z.val := by
    apply rationalize_injective
    rw [rationalize_d₃, hw, map_nsmul, ey, map_nsmul]
  refine ⟨n, hn, inclusion_injective ?_⟩
  rw [map_nsmul, natural, inclusion_class, push_q, ← map_nsmul, map_zero, ← dz]
  exact (Submodule.Quotient.mk_eq_zero (boundaries H)).mpr ⟨w,rfl⟩

end HaefligerThurston.Hopf

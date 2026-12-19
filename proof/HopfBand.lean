import WeightedCEBandComplex

/-!
# Dilation and leading coefficients of the actual truncated Lie algebras

The map T ↦ cT acts with cʲ on the j-th homogeneous piece. We use the
given grading and upper mask to construct a Lie automorphism, without
assuming a homogeneous basis or a choice of coordinates on each piece.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Band
open WeightedCE WeightedCE.Grading

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {G : Grading L}
  {a N r s : ℤ} {ha : 0 ≤ a} {c : ℚ}

def weight (G : Grading L) (c : ℚ) : L →ₗ[ℚ] L :=
  Finsupp.lsum ℚ (fun j : ℤ => (c^j) • (LinearMap.id : L →ₗ[ℚ] L)) ∘ₗ G.coeff

lemma weight_pure (c : ℚ) {x : L} (h : x ∈ G.G r) : weight G c x = (c^r) • x := by
  rw [weight, LinearMap.comp_apply,G.single _ _ h,Finsupp.lsum_single]
  rfl

lemma graded (G : Grading L) (c : ℚ) : G.Graded (weight G c) := by
  intro j x hx
  rw [weight_pure c hx]
  exact Submodule.smul_mem _ _ hx

lemma invert {x : L} (hc : c ≠ 0) (hx : x ∈ G.lower a) :
    weight G c⁻¹ (weight G c x) = x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,_,hx⟩ := hx
    rw [weight_pure c hx, map_smul, weight_pure c⁻¹ hx,
      smul_smul, inv_zpow, mul_inv_cancel₀ (zpow_ne_zero j hc), one_smul]
  | zero => simp
  | add _ _ _ _ h k => rw [map_add, map_add, h, k]
  | smul _ _ _ h => rw [map_smul, map_smul, h]

lemma weight_bracket (hc : c ≠ 0) {x y : L} (hx : x ∈ G.lower a) (hy : y ∈ G.lower a) :
    weight G c ⁅x,y⁆ = ⁅weight G c x,weight G c y⁆ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,_,hx⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k,_,hy⟩ := hy
      rw [weight_pure _ (G.bracket j k x hx y hy), weight_pure c hx, weight_pure c hy,
        zpow_add₀ hc, smul_lie, lie_smul, smul_smul]
    | zero => simp
    | add _ _ _ _ h k => rw [lie_add,map_add,map_add,lie_add,h,k]
    | smul _ _ _ h => rw [lie_smul,map_smul,map_smul,lie_smul,h]
  | zero => simp
  | add _ _ _ _ h k => rw [add_lie,map_add,map_add,add_lie,h,k]
  | smul _ _ _ h => rw [smul_lie,map_smul,map_smul,smul_lie,h]

def scaling (c : ℚ) : G.Slice a N ha →ₗ[ℚ] G.Slice a N ha where
  toFun x := ⟨weight G c (Slice.incl x), Submodule.mem_map.mpr
    ⟨_,(graded G c).lower (Slice.lower_incl x), by
      rw [(graded G c).comm _ (Slice.lower_incl x),Slice.fixed]⟩⟩
  map_add' x y := by
    apply Slice.incl_injective
    change weight G c (Slice.incl (x+y)) = weight G c (Slice.incl x) + weight G c (Slice.incl y)
    rw [map_add,map_add]
  map_smul' u x := by
    apply Slice.incl_injective
    change weight G c (Slice.incl (u • x)) = u • weight G c (Slice.incl x)
    rw [map_smul,map_smul]

lemma incl_scaling (x : G.Slice a N ha) (c : ℚ) :
    Slice.incl (scaling c x) = weight G c (Slice.incl x) := rfl

lemma scaling_inverse (hc : c ≠ 0) (x : G.Slice a N ha) :
    scaling c⁻¹ (scaling c x) = x := by
  apply Slice.incl_injective
  rw [incl_scaling,incl_scaling,invert hc (Slice.lower_incl x)]

def dilation (hc : c ≠ 0) : G.Slice a N ha ≃ₗ⁅ℚ⁆ G.Slice a N ha where
  toLinearMap := scaling c
  map_lie' := by
    intro x y
    apply Slice.incl_injective
    change weight G c (Slice.incl ⁅x,y⁆) =
      Slice.incl ⁅scaling c x,scaling c y⁆
    rw [Slice.incl_lie,Slice.incl_lie,incl_scaling,incl_scaling,
      ← (graded G c).comm N (lower_closes ha _ (Slice.lower_incl x) _ (Slice.lower_incl y)),
      weight_bracket hc (Slice.lower_incl x) (Slice.lower_incl y)]
  invFun := scaling c⁻¹
  left_inv := scaling_inverse hc
  right_inv x := by
    have h := scaling_inverse (inv_ne_zero hc) x
    rwa [inv_inv] at h

lemma dilation_pure (hc : c ≠ 0) {x : G.Slice a N ha} (hx : Slice.incl x ∈ G.G r) :
    dilation hc x = (c^r) • x := by
  apply Slice.incl_injective
  change weight G c (Slice.incl x) = Slice.incl ((c^r) • x)
  rw [map_smul,weight_pure c hx]

def layer (G : Grading L) (N : ℤ) (ha : 0 ≤ a) (r : ℤ) : Submodule ℚ (G.Slice a N ha) :=
  (G.lower r).comap Slice.incl

lemma mem_layer (x : G.Slice a N ha) : x ∈ layer G N ha a := Slice.lower_incl x

lemma bracket_mem {x y : G.Slice a N ha} (hx : x ∈ layer G N ha r) (hy : y ∈ layer G N ha s) :
    ⁅x,y⁆ ∈ layer G N ha (r+s) := by
  change Slice.incl ⁅x,y⁆ ∈ G.lower (r+s)
  rw [Slice.incl_lie]
  exact mask_lower _ (lower_pair hx hy)

lemma stable (G : Grading L) (N : ℤ) (ha : 0 ≤ a) (r : ℤ) : Stable (layer G N ha r) := by
  intro x y hy
  exact lower_mono (show r ≤ a+r by omega) (bracket_mem (mem_layer x) hy)

lemma layer_zero {x : G.Slice a N ha} (hx : x ∈ layer G N ha r) (hr : N ≤ r) : x = 0 := by
  apply Slice.incl_injective
  rw [map_zero, ← Slice.fixed x]
  exact lower_killed hx hr

lemma leading {x : L} (hx : x ∈ G.lower r) :
    ∃ y ∈ G.G r, x-y ∈ G.lower (r+1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j,hj,hx⟩ := hx
    rcases hj.eq_or_lt with h|h
    · subst j
      exact ⟨x,hx,by rw [sub_self]; exact Submodule.zero_mem _⟩
    · exact ⟨0,Submodule.zero_mem _,by rw [sub_zero]; exact pure_lower (by omega) hx⟩
  | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | add x y _ _ ix iy =>
    obtain ⟨u,hu,eu⟩ := ix
    obtain ⟨v,hv,ev⟩ := iy
    refine ⟨u+v,Submodule.add_mem _ hu hv,?_⟩
    rw [add_sub_add_comm]
    exact Submodule.add_mem _ eu ev
  | smul q x _ ix =>
    obtain ⟨u,hu,eu⟩ := ix
    exact ⟨q • u,Submodule.smul_mem _ q hu,by rw [← smul_sub]; exact Submodule.smul_mem _ q eu⟩

lemma split {x : G.Slice a N ha} (hx : x ∈ layer G N ha r) (har : a ≤ r) (hr : r < N) :
    ∃ y : G.Slice a N ha, Slice.incl y ∈ G.G r ∧ x-y ∈ layer G N ha (r+1) := by
  obtain ⟨u,hu,eu⟩ := leading (show Slice.incl x ∈ G.lower r from hx)
  have he : G.mask N u = u := by
    have e : G.mask N u = if r < N then u else 0 := mask_pure N (⟨r,u,hu⟩ : Slot G)
    rw [e, ite_eq_left hr]
  let y : G.Slice a N ha := ⟨u,Submodule.mem_map.mpr ⟨u,pure_lower har hu,he⟩⟩
  refine ⟨y,hu,?_⟩
  change Slice.incl (x-y) ∈ G.lower (r+1)
  rw [map_sub]
  exact eu

end HaefligerThurston.Hopf.Band

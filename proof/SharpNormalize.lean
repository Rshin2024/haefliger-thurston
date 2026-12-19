import SharpCut
/-! Normalization of a pairing whose cocycle law only needs to hold
with the final slot in a specified support subspace. -/

namespace HaefligerThurston.Sharp
open HaefligerThurston.WeightedCE
variable {ι A M : Type} [Fintype ι] [CommRing A] [Algebra ℚ A] [DecidableEq ι]
   (C : Chart ι A) [AddCommGroup M] [Module ℚ M]
   {S : Submodule ℚ (ι → A)}
local notation "⟪" X ", " Y "⟫" => vfBracket C X Y

lemma subtract_coboundary (B : Pairing ι A M) (hb : InnerLaw C S B)
    (L : (ι → A) →ₗ[ℚ] M) :
    InnerLaw C S (B - coboundary C L) := by
  intro P X Y hy
  simp only [LinearMap.sub_apply, cob_apply, vf_jacobi, map_sub]
  rw [← hb P X Y hy]
  abel


variable (s : Region C S)
include s

lemma scale_partial (B : Pairing ι A M) (hb : InnerLaw C S B) (j : ι) (Y : ι → A) (hy : Y ∈ S) :
    scale C B ⟪tr j,Y⟫ = (Fintype.card ι + 1 : ℕ) • B (tr j) Y := by
  have aux (i : ι) :
      B (tr i) (C.coord i • ⟪tr j,Y⟫) =
      B (tr j) ⟪tr i, C.coord i • Y⟫ - (if j=i then B (tr j) Y else 0) := by
    have hcomm := hb (tr j) (tr i) (C.coord i • Y) (s.coord Y hy i)
    rw [constant_linear, map_zero, LinearMap.zero_apply, zero_add] at hcomm
    have hh : ⟪tr j,Y⟫ = partialField C j Y := bracket_const C j Y
    rw [hh, coord_times_partial, map_sub, hcomm]
    split
    · subst i; rfl
    · simp
  have he := hb C.coord (tr j) Y hy
  rw [tr_euler, map_neg, LinearMap.neg_apply] at he
  change (∑ i, B (tr i) (C.coord i • ⟪tr j,Y⟫)) - B C.coord ⟪tr j,Y⟫ = _
  simp only [aux, Finset.sum_sub_distrib]
  rw [← map_sum, sum_scaled_partial, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ j),
      map_add, map_nsmul, ← he]
  abel

lemma normalized_tr (B : Pairing ι A M) (hb : InnerLaw C S B) (i : ι) (X : ι → A) (hx : X ∈ S) :
    (B - coboundary C (normalize C B)) (tr i) X = 0 := by
  have nz : (↑(Fintype.card ι)+1:ℚ) ≠ 0 := by positivity
  rw [LinearMap.sub_apply, LinearMap.sub_apply, cob_apply, normalize, LinearMap.smul_apply,
    scale_partial C s B hb _ _ hx, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  simp [nz]

lemma normalized_euler (B : Pairing ι A M) (hb : InnerLaw C S B) (Y : ι → A) (hy : Y ∈ S) :
    (B - coboundary C (normalize C B)) C.coord Y = 0 := by
  have h :
      (∑ i, B (tr i) (C.coord i • Y)) =
      normalize C B ((Fintype.card ι + 1 : ℕ) • Y + ⟪C.coord,Y⟫) := by
    rw [← sum_scaled_partial, map_sum]
    apply Finset.sum_congr rfl; intro i _
    exact sub_eq_zero.mp (normalized_tr C s B hb i _ (s.coord Y hy i))
  rw [map_add, map_nsmul, normalize_scale] at h
  have defn : scale C B Y = (∑ i, B (tr i) (C.coord i • Y)) - B C.coord Y := rfl
  rw [defn] at h
  rw [LinearMap.sub_apply, LinearMap.sub_apply, cob_apply]
  calc
    B C.coord Y - normalize C B ⟪C.coord,Y⟫ =
        (∑ i, B (tr i) (C.coord i • Y)) -
        ((∑ i, B (tr i) (C.coord i • Y)) - B C.coord Y + normalize C B ⟪C.coord,Y⟫) := by abel
    _ = 0 := sub_eq_zero.mpr h

lemma euler_zero_test (B : Pairing ι A M) (hb : InnerLaw C S B)
    (ht : ∀ i X, X ∈ S → B (tr i) X = 0) (he : ∀ X, X ∈ S → B C.coord X = 0)
    (P : ι → A) (hp : ∀ i X, X ∈ S → B ⟪tr i,P⟫ X = 0) (Y : ι → A) (hy : Y ∈ S) :
    B ⟪C.coord,P⟫ Y = (Fintype.card ι + 1 : ℕ) • B P Y := by
  have hkill (i : ι) (X : ι → A) (hx : X ∈ S) : B P ⟪tr i,X⟫ = 0 := by
    have ee := hb (tr i) P X hx
    rw [ht _ _ (s.mixed P X hx), hp _ _ hx, zero_add] at ee
    exact ee
  have hsum : B P (∑ i, ⟪tr i,C.coord i • Y⟫) = 0 := by
    rw [map_sum]; exact Finset.sum_eq_zero (fun i _ => hkill _ _ (s.coord Y hy i))
  rw [sum_scaled_partial, map_add, map_nsmul] at hsum
  have eq := hb C.coord P Y hy
  rw [he _ (s.mixed _ _ hy)] at eq
  exact add_right_cancel (eq.trans hsum.symm)

lemma kills_linear (B : Pairing ι A M) (hb : InnerLaw C S B)
    (ht : ∀ i X, X ∈ S → B (tr i) X = 0) (he : ∀ X, X ∈ S → B C.coord X = 0)
    (i j : ι) (Y : ι → A) (hy : Y ∈ S) : B (shear C i j) Y = 0 := by
  have hp (k : ι) (X : ι → A) (hx : X ∈ S) : B ⟪tr k,shear C i j⟫ X = 0 := by
    rw [tr_linear]; split <;> simp [ht _ _ hx]
  have h := euler_zero_test C s B hb ht he _ hp Y hy
  rw [euler_linear, map_zero, LinearMap.zero_apply, ← Nat.cast_smul_eq_nsmul ℚ] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (by positivity)

lemma kills_quad [Nonempty ι] (B : Pairing ι A M) (hb : InnerLaw C S B)
    (ht : ∀ i X, X ∈ S → B (tr i) X = 0) (he : ∀ X, X ∈ S → B C.coord X = 0)
    (i : ι) (Y : ι → A) (hy : Y ∈ S) : B (quad C i) Y = 0 := by
  have hd (X : ι → A) (hx : X ∈ S) : B (dilation C i) X = 0 := kills_linear C s B hb ht he i i X hx
  have hp (k : ι) (X : ι → A) (hx : X ∈ S) : B ⟪tr k,quad C i⟫ X = 0 := by
    rw [tr_quad]; split <;> simp [hd X hx]
  have h := euler_zero_test C s B hb ht he _ hp Y hy
  rw [euler_quad, add_smul, one_smul] at h
  have hz : (Fintype.card ι) • B (quad C i) Y = 0 := by
    apply add_right_cancel (b := B (quad C i) Y)
    simpa using h.symm
  rw [← Nat.cast_smul_eq_nsmul ℚ] at hz
  have hp' := Fintype.card_pos (α := ι)
  exact (smul_eq_zero.mp hz).resolve_left (by positivity)


end HaefligerThurston.Sharp


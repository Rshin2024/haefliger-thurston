import Casimir

/-!
# Algebraic two-cocycle calculation for a coordinate algebra

If X↦[P,X] acts on vector fields over a commutative rational differential
algebra with at least two independent coordinates, every rational bilinear
map satisfying the Lie two-cocycle identity factors through the bracket.
No continuity of the bilinear map is assumed.
-/
namespace HaefligerThurston

variable {ι A M : Type} [Fintype ι] [CommRing A] [Algebra ℚ A] [DecidableEq ι]
   (C : Chart ι A) [AddCommGroup M] [Module ℚ M]

local notation "⟪" X ", " Y "⟫" => vfBracket C X Y

theorem act_subfield (P Q : ι → A) (x : A) :
    act C (P-Q) x = act C P x - act C Q x := by
  simp [act, sub_mul, Finset.sum_sub_distrib]

theorem vf_lin_left (X Y Z : ι → A) :
    ⟪X+Y,Z⟫ = ⟪X,Z⟫ + ⟪Y,Z⟫ := by
  funext i
  simp only [vfBracket, act, Pi.add_apply, map_add, mul_add, add_mul, Finset.sum_add_distrib]
  abel

theorem vf_lin_right (X Y Z : ι → A) :
    ⟪X,Y+Z⟫ = ⟪X,Y⟫ + ⟪X,Z⟫ := by
  funext i
  simp only [vfBracket, act, Pi.add_apply, map_add, mul_add, add_mul, Finset.sum_add_distrib]
  abel

theorem vf_smul_left (q : ℚ) (X Y : ι → A) :
    ⟪q • X,Y⟫ = q • ⟪X,Y⟫ := by
  funext i
  simp [vfBracket, act, smul_sub, Finset.smul_sum]

theorem vf_smul_right (q : ℚ) (X Y : ι → A) :
    ⟪X,q • Y⟫ = q • ⟪X,Y⟫ := by
  funext i
  simp [vfBracket, act, smul_sub, Finset.smul_sum]

def bracketMap : (ι → A) →ₗ[ℚ] (ι → A) →ₗ[ℚ] (ι → A) :=
  LinearMap.mk₂ ℚ (vfBracket C) (vf_lin_left C)
    (vf_smul_left C) (vf_lin_right C) (vf_smul_right C)

abbrev Pairing (ι A M : Type) [CommRing A] [Algebra ℚ A]
    [AddCommGroup M] [Module ℚ M] := (ι → A) →ₗ[ℚ] (ι → A) →ₗ[ℚ] M

def IsCocycle (B : Pairing ι A M) : Prop :=
  ∀ P X Y, B ⟪P,X⟫ Y + B X ⟪P,Y⟫ = B P ⟪X,Y⟫

def coboundary (L : (ι → A) →ₗ[ℚ] M) : Pairing ι A M :=
  LinearMap.mk₂ ℚ (fun X Y => L ⟪X,Y⟫)
    (by intros; rw [vf_lin_left, map_add])
    (by intros; rw [vf_smul_left, map_smul])
    (by intros; rw [vf_lin_right, map_add])
    (by intros; rw [vf_smul_right, map_smul])

@[simp] lemma cob_apply (L : (ι → A) →ₗ[ℚ] M) (X Y : ι → A) :
    coboundary C L X Y = L ⟪X,Y⟫ := rfl

lemma subtract_coboundary (B : Pairing ι A M) (hb : IsCocycle C B)
    (L : (ι → A) →ₗ[ℚ] M) :
    IsCocycle C (B - coboundary C L) := by
  intro P X Y
  simp only [LinearMap.sub_apply, cob_apply, vf_jacobi, map_sub]
  rw [← hb P X Y]
  abel

def scale (B : Pairing ι A M) : (ι → A) →ₗ[ℚ] M where
  toFun Y := (∑ i, B (tr i) (C.coord i • Y)) - B C.coord Y
  map_add' X Y := by
    simp only [smul_add, map_add, Finset.sum_add_distrib]
    abel
  map_smul' q Y := by
    simp only [RingHom.id_apply, smul_comm (C.coord _) q, map_smul,
               smul_sub, Finset.smul_sum]

def normalize (B : Pairing ι A M) : (ι → A) →ₗ[ℚ] M :=
  ((↑(Fintype.card ι):ℚ)+1)⁻¹ • scale C B

def partialField (i : ι) (X : ι → A) : ι → A :=
  fun j => C.d i (X j)

lemma constant_linear (i j : ι) :
    ⟪tr i,tr j⟫ = 0 := by simp [tr, bracket_axis]

lemma tr_euler (j : ι) :
    ⟪C.coord,tr j⟫ = -(tr j) := by
  funext k
  rw [bracket_apply, act_coord]
  simp only [tr,axis,Pi.neg_apply]; split <;> simp [act]

lemma coord_times_partial (j i : ι) (Y : ι → A) :
    C.coord i • partialField C j Y =
    ⟪tr j, C.coord i • Y⟫ - (if j=i then Y else 0) := by
  funext k
  unfold tr
  rw [bracket_const, Pi.sub_apply]
  simp only [Pi.smul_apply, smul_eq_mul, Derivation.leibniz, C.onCoord, partialField]
  split <;> simp

lemma sum_scaled_partial (Y : ι → A) :
    (∑ i, ⟪tr i, C.coord i • Y⟫) =
        (Fintype.card ι + 1 : ℕ) • Y + ⟪C.coord,Y⟫ := by
  unfold tr
  rw [euler_split, sub_add_cancel]


lemma scale_partial (B : Pairing ι A M) (hb : IsCocycle C B) (j : ι) (Y : ι → A) :
    scale C B ⟪tr j,Y⟫ = (Fintype.card ι + 1 : ℕ) • B (tr j) Y := by
  have aux (i : ι) :
      B (tr i) (C.coord i • ⟪tr j,Y⟫) =
      B (tr j) ⟪tr i, C.coord i • Y⟫ - (if j=i then B (tr j) Y else 0) := by
    have hcomm := hb (tr j) (tr i) (C.coord i • Y)
    rw [constant_linear, map_zero, LinearMap.zero_apply, zero_add] at hcomm
    have hh : ⟪tr j,Y⟫ = partialField C j Y := bracket_const C j Y
    rw [hh, coord_times_partial, map_sub, hcomm]
    split
    · subst i; rfl
    · simp
  have he := hb C.coord (tr j) Y
  rw [tr_euler, map_neg, LinearMap.neg_apply] at he
  change (∑ i, B (tr i) (C.coord i • ⟪tr j,Y⟫)) - B C.coord ⟪tr j,Y⟫ = _
  simp only [aux, Finset.sum_sub_distrib]
  rw [← map_sum, sum_scaled_partial, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ j),
      map_add, map_nsmul, ← he]
  abel

lemma normalize_scale (B : Pairing ι A M) (Y : ι → A) :
    (Fintype.card ι + 1 : ℕ) • normalize C B Y = scale C B Y := by
  have nz : (↑(Fintype.card ι)+1:ℚ) ≠ 0 := by positivity
  rw [← Nat.cast_smul_eq_nsmul ℚ, normalize, LinearMap.smul_apply, smul_smul]
  simp [nz]

lemma normalized_tr (B : Pairing ι A M) (hb : IsCocycle C B) (i : ι) (X : ι → A) :
    (B - coboundary C (normalize C B)) (tr i) X = 0 := by
  have nz : (↑(Fintype.card ι)+1:ℚ) ≠ 0 := by positivity
  rw [LinearMap.sub_apply, LinearMap.sub_apply, cob_apply, normalize, LinearMap.smul_apply,
    scale_partial C B hb, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  simp [nz]

lemma normalized_euler (B : Pairing ι A M) (hb : IsCocycle C B) (Y : ι → A) :
    (B - coboundary C (normalize C B)) C.coord Y = 0 := by
  have h :
      (∑ i, B (tr i) (C.coord i • Y)) =
      normalize C B ((Fintype.card ι + 1 : ℕ) • Y + ⟪C.coord,Y⟫) := by
    rw [← sum_scaled_partial, map_sum]
    apply Finset.sum_congr rfl; intro i _
    exact sub_eq_zero.mp (normalized_tr C B hb i _)
  rw [map_add, map_nsmul, normalize_scale] at h
  have defn : scale C B Y = (∑ i, B (tr i) (C.coord i • Y)) - B C.coord Y := rfl
  rw [defn] at h
  rw [LinearMap.sub_apply, LinearMap.sub_apply, cob_apply]
  calc
    B C.coord Y - normalize C B ⟪C.coord,Y⟫ =
        (∑ i, B (tr i) (C.coord i • Y)) -
        ((∑ i, B (tr i) (C.coord i • Y)) - B C.coord Y + normalize C B ⟪C.coord,Y⟫) := by abel
    _ = 0 := sub_eq_zero.mpr h

lemma euler_zero_test (B : Pairing ι A M) (hb : IsCocycle C B)
    (ht : ∀ i X, B (tr i) X = 0) (he : ∀ X, B C.coord X = 0)
    (P : ι → A) (hp : ∀ i X, B ⟪tr i,P⟫ X = 0) (Y : ι → A) :
    B ⟪C.coord,P⟫ Y = (Fintype.card ι + 1 : ℕ) • B P Y := by
  have hkill (i : ι) (X : ι → A) : B P ⟪tr i,X⟫ = 0 := by
    have ee := hb (tr i) P X
    rw [ht, hp, zero_add] at ee
    exact ee
  have hsum : B P (∑ i, ⟪tr i,C.coord i • Y⟫) = 0 := by
    simp only [map_sum, hkill, Finset.sum_const_zero]
  rw [sum_scaled_partial, map_add, map_nsmul] at hsum
  have eq := hb C.coord P Y
  rw [he] at eq
  exact add_right_cancel (eq.trans hsum.symm)

lemma euler_linear (i j : ι) : ⟪C.coord,shear C i j⟫ = 0 := by
  funext k; rw [bracket_apply, act_coord]
  unfold shear axis
  split
  · simp
  · simp [act]

lemma euler_quad (i : ι) : ⟪C.coord,quad C i⟫ = quad C i := by
  funext k; rw [bracket_apply, act_coord]
  unfold quad axis; split
  · rw [pow_two, act_mul, act_coord]; ring
  · simp [act]

lemma tr_linear (i j k : ι) :
    ⟪tr k,shear C i j⟫ = if k=j then tr i else 0 := by
  simp [tr, shear, bracket_axis,C.onCoord]
  split <;> simp

lemma tr_quad (i k : ι) :
    ⟪tr k,quad C i⟫ = if k=i then dilation C i + dilation C i else 0 := by
  simp [tr, quad, bracket_axis,C.onCoord,pow_two,Derivation.leibniz,smul_eq_mul,dilation]
  split <;> simp



lemma inv_of_killed (B : Pairing ι A M) (hb : IsCocycle C B)
    (P : ι → A) (hp : ∀ X, B P X = 0) : Invariant C B P := by
  intro X Y
  rw [hb, hp]

lemma kills_linear (B : Pairing ι A M) (hb : IsCocycle C B)
    (ht : ∀ i X, B (tr i) X = 0) (he : ∀ X, B C.coord X = 0)
    (i j : ι) (Y : ι → A) : B (shear C i j) Y = 0 := by
  have hp (k : ι) (X : ι → A) : B ⟪tr k,shear C i j⟫ X = 0 := by
    rw [tr_linear]; split <;> simp [ht]
  have h := euler_zero_test C B hb ht he _ hp Y
  rw [euler_linear, map_zero, LinearMap.zero_apply, ← Nat.cast_smul_eq_nsmul ℚ] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (by positivity)

lemma kills_quad [Nonempty ι] (B : Pairing ι A M) (hb : IsCocycle C B)
    (ht : ∀ i X, B (tr i) X = 0) (he : ∀ X, B C.coord X = 0)
    (i : ι) (Y : ι → A) : B (quad C i) Y = 0 := by
  have hd (X : ι → A) : B (dilation C i) X = 0 := kills_linear C B hb ht he i i X
  have hp (k : ι) (X : ι → A) : B ⟪tr k,quad C i⟫ X = 0 := by
    rw [tr_quad]; split <;> simp [hd]
  have h := euler_zero_test C B hb ht he _ hp Y
  rw [euler_quad, add_smul, one_smul] at h
  have hz : (Fintype.card ι) • B (quad C i) Y = 0 := by
    apply add_right_cancel (b := B (quad C i) Y)
    simpa using h.symm
  rw [← Nat.cast_smul_eq_nsmul ℚ] at hz
  have hp' := Fintype.card_pos (α := ι)
  exact (smul_eq_zero.mp hz).resolve_left (by positivity)

/-- The cocycle is exactly the coboundary of the explicit normalization.
    This uses no topology on the variables or coefficients. -/
theorem cocycle_exact [Nontrivial ι] (B : Pairing ι A M) (hb : IsCocycle C B) :
    B = coboundary C (normalize C B) := by
  let R := B - coboundary C (normalize C B)
  have hr : IsCocycle C R := subtract_coboundary C B hb _
  have ht : ∀ i X, R (tr i) X = 0 := normalized_tr C B hb
  have he : ∀ X, R C.coord X = 0 := normalized_euler C B hb
  have hs (i j : ι) := inv_of_killed C R hr _ (kills_linear C R hr ht he i j)
  have hq (i : ι) := inv_of_killed C R hr _ (kills_quad C R hr ht he i)
  apply LinearMap.ext; intro X; apply LinearMap.ext; intro Y
  exact sub_eq_zero.mp (invariant_vanish C R (fun i => inv_of_killed C R hr _ (ht i))
    (fun i => hs i i) hq hs X Y)

end HaefligerThurston

import VectorFields

/-! Low-degree calculation: the action of three vector fields in a single
coordinate separates different vector-field directions. Coefficient ring A,
derivations and coordinates are arbitrary as in VectorFields.lean. -/
namespace HaefligerThurston

variable {ι A : Type} [Fintype ι] [CommRing A] [Algebra ℚ A] [DecidableEq ι]
  (C : Chart ι A)

def tr (i : ι) := axis i (1:A)
def dilation (i : ι) := axis i (C.coord i)
def quad (i : ι) := axis i (C.coord i ^ 2)
def shear (i j : ι) := axis i (C.coord j)

local notation "⟪" X ", " Y "⟫" => vfBracket C X Y

def cas (i : ι) (X : ι → A) :=
  let a := tr (A:=A) i
  let d := dilation C i
  let q := quad C i
  ⟪d, ⟪d,X⟫⟫ + ⟪d, ⟪d,X⟫⟫ - (⟪a, ⟪q,X⟫⟫ + ⟪q, ⟪a,X⟫⟫)

theorem cas_same (i : ι) (f : A) :
    cas C i (axis i f) = (4:ℕ) • axis i f := by
  have br (u v : A) : ⟪axis i u,axis i v⟫ = axis i (u*C.d i v - v*C.d i u) := by
    rw [bracket_axis,axis_sub]
  unfold cas tr dilation quad
  simp only [br, ← axis_add, ← axis_sub]
  have hfour : (4:ℕ) • axis i f = axis i (f+f+f+f) := by
    simp only [axis_add]; abel
  rw [hfour]
  have h1 : C.d i 1 = 0 := by simp
  congr 1
  simp only [pow_two, Derivation.leibniz, smul_eq_mul, h1, C.onCoord,
    ite_true, map_sub, map_add, map_zero]
  ring

theorem cas_cross (i j : ι) (neq : i ≠ j) (f : A) :
    cas C i (axis j f) = 0 := by
  have br (u v : A) (hu : C.d j u=0) :
      ⟪axis i u,axis j v⟫ = axis j (u*C.d i v) := by
    rw [bracket_axis,hu,mul_zero,axis_zero,sub_zero]
  have h1 : C.d j 1 = 0 := by simp
  have h2 : C.d j (C.coord i) = 0 := by simp [C.onCoord,Ne.symm neq]
  have h3 : C.d j (C.coord i ^ 2) = 0 := by simp [pow_two, Derivation.leibniz, h2]
  unfold cas tr dilation quad
  simp only [br _ _ h1, br _ _ h2, br _ _ h3, ← axis_add, ← axis_sub]
  simp only [pow_two, Derivation.leibniz, smul_eq_mul, C.onCoord, ite_true, one_mul]
  ring_nf
  simp

theorem shear_acts (i j : ι) (neq : i ≠ j) (f : A) :
    ⟪shear C i j,axis j f⟫ =
      axis j (C.coord j * C.d i f) - axis i f ∧
    ⟪shear C i j,axis i f⟫ =
      axis i (C.coord j * C.d i f) := by
  simp [shear,bracket_axis,C.onCoord,neq]


variable {M : Type} [AddCommGroup M] [Module ℚ M]

def Invariant (B : (ι → A) →ₗ[ℚ] (ι → A) →ₗ[ℚ] M) (P : ι → A) : Prop :=
  ∀ X Y, B (vfBracket C P X) Y + B X (vfBracket C P Y) = 0

theorem transfer_two (B : (ι → A) →ₗ[ℚ] (ι → A) →ₗ[ℚ] M)
    {P Q : ι → A} (hp : Invariant C B P) (hq : Invariant C B Q) (X Y : ι → A) :
    B ⟪P,⟪Q,X⟫⟫ Y = B X ⟪Q,⟪P,Y⟫⟫ := by
  rw [eq_neg_of_add_eq_zero_left (hp _ _),
      eq_neg_of_add_eq_zero_left (hq _ _), neg_neg]

theorem transfer_cas (B : (ι → A) →ₗ[ℚ] (ι → A) →ₗ[ℚ] M)
    (i : ι) (ht : Invariant C B (tr i)) (hd : Invariant C B (dilation C i))
    (hq : Invariant C B (quad C i)) (X Y : ι → A) :
    B (cas C i X) Y = B X (cas C i Y) := by
  unfold cas
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  rw [transfer_two C B hd hd, transfer_two C B ht hq, transfer_two C B hq ht]
  abel

theorem invariant_vanish [Nontrivial ι]
    (B : (ι → A) →ₗ[ℚ] (ι → A) →ₗ[ℚ] M)
    (ht : ∀ i, Invariant C B (tr i)) (hd : ∀ i, Invariant C B (dilation C i))
    (hq : ∀ i, Invariant C B (quad C i)) (hs : ∀ i j, Invariant C B (shear C i j))
    (X Y : ι → A) : B X Y = 0 := by
  have cross (i j : ι) (h : i ≠ j) (f g : A) : B (axis i f) (axis j g) = 0 := by
    have e := transfer_cas C B i (ht i) (hd i) (hq i) (axis i f) (axis j g)
    rw [cas_same, cas_cross C i j h, map_nsmul, LinearMap.smul_apply, map_zero] at e
    have t : (↑(4:ℕ) : ℚ) • B (axis i f) (axis j g) = 0 := by
      rw [Nat.cast_smul_eq_nsmul]; exact e
    exact (smul_eq_zero.mp t).resolve_left (by norm_num)
  have diag (i : ι) (f g : A) : B (axis i f) (axis i g) = 0 := by
    obtain ⟨j,h⟩ := exists_ne i
    have eq := hs i j (axis j f) (axis i g)
    rw [(shear_acts C i j (Ne.symm h) f).1,
        (shear_acts C i j (Ne.symm h) g).2, map_sub, LinearMap.sub_apply,
        cross j i h, cross j i h, zero_sub, add_zero, neg_eq_zero] at eq
    exact eq
  rw [← axis_sum X, map_sum, LinearMap.sum_apply, ← axis_sum Y]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : i=j
  · subst j; apply diag
  · apply cross i j h

end HaefligerThurston

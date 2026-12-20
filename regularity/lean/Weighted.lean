import Cocycle

/-!
# Transferring formal powers without balancing the tensor product

Let B(a,b) be a rational bilinear pairing of two vector fields of
individual weights a and b. We do not assume that a power may be
moved between the two slots of a rational tensor.
-/

namespace HaefligerThurston

variable {ι A M : Type} [Fintype ι] [CommRing A] [Algebra ℚ A] [DecidableEq ι]
   (C : Chart ι A) [AddCommGroup M] [Module ℚ M]
   (B : ℕ → ℕ → Pairing ι A M) (q : ℕ)
local notation "⟪" X ", " Y "⟫" => vfBracket C X Y

def WeightLaw : Prop :=
  ∀ a b c : ℕ, q ≤ a → q ≤ b → q ≤ c → ∀ P X Y,
    B (a+b) c ⟪P,X⟫ Y + B b (a+c) X ⟪P,Y⟫ = B a (b+c) P ⟪X,Y⟫

def shiftDefect (B : ℕ → ℕ → Pairing ι A M) (m a b : ℕ) :=
  B (a+m) b - B a (b+m)

theorem transfer_one_weight (hb : WeightLaw C B q) (m a b : ℕ)
    (ha : q ≤ a) (hb' : q ≤ b) (P X Y : ι → A) :
    shiftDefect B m (q+a) b ⟪P,X⟫ Y = -shiftDefect B m a (q+b) X ⟪P,Y⟫ := by
  have e := hb q (a+m) b (le_refl _) (by omega) hb' P X Y
  have f := hb q a (b+m) (le_refl _) ha (by omega) P X Y
  rw [show a+m+b = a+(b+m) from by omega, ← Nat.add_assoc q a m] at e
  rw [← Nat.add_assoc q b m] at f
  simp only [shiftDefect,LinearMap.sub_apply]
  rw [← sub_eq_iff_eq_add.mpr e.symm, ← sub_eq_iff_eq_add.mpr f.symm]
  abel

theorem transfer_two_weight (hb : WeightLaw C B q) (m a b : ℕ)
    (ha : q ≤ a) (hb' : q ≤ b) (P Q X Y : ι → A) :
    shiftDefect B m (q+(q+a)) b ⟪P,⟪Q,X⟫⟫ Y =
       shiftDefect B m a (q+(q+b)) X ⟪Q,⟪P,Y⟫⟫ := by
  rw [transfer_one_weight C B q hb m (q+a) b (by omega) hb',
      transfer_one_weight C B q hb m a (q+b) ha (by omega), neg_neg]

theorem transfer_cas_weight (hb : WeightLaw C B q) (m a b : ℕ)
    (ha : q ≤ a) (hb' : q ≤ b) (i : ι) (X Y : ι → A) :
    shiftDefect B m (q+(q+a)) b (cas C i X) Y =
       shiftDefect B m a (q+(q+b)) X (cas C i Y) := by
  unfold cas
  simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
  simp only [transfer_two_weight C B q hb m a b ha hb']
  abel

theorem cross_weight (hb : WeightLaw C B q) (m a b : ℕ)
    (ha : 3*q ≤ a) (hb' : q ≤ b)
    (i j : ι) (hij : i ≠ j) (f g : A) :
    shiftDefect B m a b (axis i f) (axis j g) = 0 := by
  have e := transfer_cas_weight C B q hb m (a-2*q) b (by omega) hb' i (axis i f) (axis j g)
  rw [cas_same,cas_cross C i j hij, map_nsmul,LinearMap.smul_apply,map_zero,
      show q+(q+(a-2*q))=a from by omega] at e
  have t : (↑(4:ℕ) : ℚ) • shiftDefect B m a b (axis i f) (axis j g) = 0 := by
    rw [Nat.cast_smul_eq_nsmul]; exact e
  exact (smul_eq_zero.mp t).resolve_left (by norm_num)

theorem transfer_weight [Nontrivial ι] (hb : WeightLaw C B q) (m a b : ℕ)
    (ha : 4*q ≤ a) (hb' : q ≤ b) (X Y : ι → A) :
    B (a+m) b X Y = B a (b+m) X Y := by
  have diag (i : ι) (f g : A) : shiftDefect B m a b (axis i f) (axis i g) = 0 := by
    obtain ⟨j,h⟩ := exists_ne i
    have e := transfer_one_weight C B q hb m (a-q) b (by omega) hb'
      (shear C i j) (axis j f) (axis i g)
    rw [(shear_acts C i j (Ne.symm h) f).1, (shear_acts C i j (Ne.symm h) g).2,
        show q+(a-q)=a from by omega, map_sub, LinearMap.sub_apply,
        cross_weight C B q hb m a b (by omega) hb' j i h,
        cross_weight C B q hb m (a-q) (q+b) (by omega) (by omega) j i h,
        zero_sub, neg_zero, neg_eq_zero] at e
    exact e
  apply sub_eq_zero.mp
  change shiftDefect B m a b X Y = 0
  rw [← axis_sum X, map_sum, LinearMap.sum_apply, ← axis_sum Y]
  apply Finset.sum_eq_zero; intro i _
  rw [map_sum]; apply Finset.sum_eq_zero; intro j _
  by_cases h : i=j
  · subst j; apply diag
  · exact cross_weight C B q hb m a b (by omega) hb' i j h _ _

theorem fixed_total [Nontrivial ι] (hb : WeightLaw C B q) (m a b : ℕ)
    (ha : 4*q ≤ a) (hb' : 4*q ≤ b) (ht : a+b=m) (X Y : ι → A) :
    B a b X Y = B (4*q) (m-4*q) X Y := by
  have h := transfer_weight C B q hb (a-4*q) (4*q) b (le_refl _) (by omega) X Y
  rw [show 4*q+(a-4*q)=a from by omega, show b+(a-4*q)=m-4*q from by omega] at h
  exact h

theorem weighted_exact [Nontrivial ι] (hb : WeightLaw C B q)
    (m : ℕ) (hm : 12*q ≤ m) :
    ∃ L : (ι → A) →ₗ[ℚ] M, ∀ a b : ℕ, 4*q ≤ a → 4*q ≤ b → a+b=m →
        ∀ X Y : ι → A, B a b X Y = L ⟪X,Y⟫ := by
  let H := B (4*q) (m-4*q)
  have hH : IsCocycle C H := by
    intro P X Y
    have h := hb (4*q) (4*q) (m-8*q) (by omega) (by omega) (by omega) P X Y
    rw [fixed_total C B q hb m (4*q+4*q) (m-8*q) (by omega) (by omega) (by omega),
        show 4*q+(m-8*q)=m-4*q from by omega] at h
    exact h
  refine ⟨normalize C H, ?_⟩
  intro a b ha hb' ht X Y
  rw [fixed_total C B q hb m a b ha hb' ht]
  exact congrArg (fun U : Pairing ι A M => U X Y) (cocycle_exact C H hH)

end HaefligerThurston


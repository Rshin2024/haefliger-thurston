import WeightedCEObstruction
import Weighted

/-!
# Sharp upper-cutoff loss in degree two, lower bound

A current family sends X to T^i X. The chart version below also permits
a fixed cutoff on unrestricted factors, provided brackets with a supported
factor are unchanged. This is enough for the Casimir transfer calculation.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section

namespace Grading

variable {L V : Type} [LieRing L] [LieAlgebra ℚ L] {G : Grading L}
  [AddCommGroup V] [Module ℚ V]

/-- T^j applied to X, with the bracket relation required only on the
support subspace. Output exponents here are nonnegative. -/
structure Current (G : Grading L) (bracket : V → V → V) (S : Submodule ℚ V) where
  T : ℕ → V →ₗ[ℚ] L
  homogeneous : ∀ (i : ℕ) x, T i x ∈ G.G i
  mixed : ∀ i j x y, y ∈ S → ⁅T i x,T j y⁆ = T (i+j) (bracket x y)

namespace Current

variable {r : V → V → V} {S : Submodule ℚ V} (C : Current G r S)

def atWt (i : ℕ) (x : V) : Slot G := ⟨i,C.T i x,C.homogeneous i x⟩

/-- If the source has a nonzero bracket in the first deleted weight N,
an upper cutoff loss smaller than b cannot kill H₂. Here x,y are fixed
and the degrees are a and N−a. -/
theorem obstruction {x y : V} {a b N U : ℕ} (hy : y ∈ S)
    (hne : C.T N (r x y) ≠ 0) (hba : b ≤ a) (hN : 2*a ≤ N)
    (hUN : U ≤ N) (h : N < U+b) :
    ∃ z ∈ G.band a N 2, G.bd N z = 0 ∧ ¬∃ w ∈ G.band b U 3, G.bd U w = G.cut U z := by
  let X := C.atWt a x
  let Y := C.atWt (N-a) y
  have wx : X.wt = a := rfl
  have wy : Y.wt = (↑(N-a) : ℤ) := rfl
  have c : ⁅X.val,Y.val⁆ ≠ 0 := by
    change ⁅C.T a x,C.T (N-a) y⁆ ≠ 0
    rw [C.mixed _ _ _ _ hy,Nat.add_sub_of_le (by omega)]
    exact hne
  have e := pair_obstruction (x := X) (y := Y) (a := a) (b := b) (N := N) (U := U)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  exact ⟨_,e⟩

end Current
end Grading

variable {ι A M : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
  [AddCommGroup M] [Module ℚ M] {C : Chart ι A} {S : Submodule ℚ (ι → A)}
  {B : ℕ → ℕ → Pairing ι A M} {q : ℕ}

local notation "⟪" X ", " Y "⟫" => vfBracket C X Y

structure Supported (C : Chart ι A) (S : Submodule ℚ (ι → A)) : Prop where
  mixed : ∀ P X, X ∈ S → vfBracket C P X ∈ S
  axes : ∀ X ∈ S, ∀ i j, axis i (X j) ∈ S

def RestrictedLaw (C : Chart ι A) (S : Submodule ℚ (ι → A))
    (B : ℕ → ℕ → Pairing ι A M) (q : ℕ) : Prop :=
  ∀ a b c : ℕ, q ≤ a → q ≤ b → q ≤ c → ∀ P X Y, X ∈ S → Y ∈ S →
    B (a+b) c (vfBracket C P X) Y + B b (a+c) X (vfBracket C P Y) =
      B a (b+c) P (vfBracket C X Y)

namespace RestrictedLaw
variable (law : RestrictedLaw C S B q) (s : Supported C S)

include law in
lemma one (m a b : ℕ) (ha : q ≤ a) (hb : q ≤ b) (P : ι → A)
    {X Y : ι → A} (hx : X ∈ S) (hy : Y ∈ S) :
    shiftDefect B m (q+a) b ⟪P,X⟫ Y = -shiftDefect B m a (q+b) X ⟪P,Y⟫ := by
  have e := law q (a+m) b le_rfl (by omega) hb P X Y hx hy
  have f := law q a (b+m) le_rfl ha (by omega) P X Y hx hy
  rw [show a+m+b = a+(b+m) from by omega, ← Nat.add_assoc q a m] at e
  rw [← Nat.add_assoc q b m] at f
  simp only [shiftDefect,LinearMap.sub_apply]
  rw [← sub_eq_iff_eq_add.mpr e.symm, ← sub_eq_iff_eq_add.mpr f.symm]
  abel

include law s

lemma two (m a b : ℕ) (ha : q ≤ a) (hb : q ≤ b) (P Q : ι → A)
    {X Y : ι → A} (hx : X ∈ S) (hy : Y ∈ S) :
    shiftDefect B m (q+(q+a)) b ⟪P,⟪Q,X⟫⟫ Y =
       shiftDefect B m a (q+(q+b)) X ⟪Q,⟪P,Y⟫⟫ := by
  rw [law.one m (q+a) b (by omega) hb P (s.mixed Q X hx) hy,
      law.one m a (q+b) ha (by omega) Q hx (s.mixed P Y hy),neg_neg]

lemma cas_transfer (m a b : ℕ) (ha : q ≤ a) (hb : q ≤ b) (i : ι)
    {X Y : ι → A} (hx : X ∈ S) (hy : Y ∈ S) :
    shiftDefect B m (q+(q+a)) b (cas C i X) Y =
       shiftDefect B m a (q+(q+b)) X (cas C i Y) := by
  unfold cas
  simp only [map_add,map_sub,LinearMap.add_apply,LinearMap.sub_apply]
  rw [law.two s m a b ha hb _ _ hx hy,law.two s m a b ha hb _ _ hx hy,
    law.two s m a b ha hb _ _ hx hy]
  abel

lemma cross (m a b : ℕ) (ha : 3*q ≤ a) (hb : q ≤ b) (i j : ι) (hij : i ≠ j)
    {f g : A} (hx : axis i f ∈ S) (hy : axis j g ∈ S) :
    shiftDefect B m a b (axis i f) (axis j g) = 0 := by
  have e := law.cas_transfer s m (a-2*q) b (by omega) hb i hx hy
  rw [cas_same,cas_cross C i j hij,map_nsmul,LinearMap.smul_apply,map_zero,
    show q+(q+(a-2*q))=a from by omega] at e
  have t : (↑(4:ℕ) : ℚ) • shiftDefect B m a b (axis i f) (axis j g) = 0 := by
    rw [Nat.cast_smul_eq_nsmul]; exact e
  exact (smul_eq_zero.mp t).resolve_left (by norm_num)

theorem transfer [Nontrivial ι] (m a b : ℕ) (ha : 4*q ≤ a) (hb : q ≤ b)
    {X Y : ι → A} (hx : X ∈ S) (hy : Y ∈ S) : B (a+m) b X Y = B a (b+m) X Y := by
  apply sub_eq_zero.mp
  change shiftDefect B m a b X Y = 0
  rw [← axis_sum X,map_sum,LinearMap.sum_apply,← axis_sum Y]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hij : i=j
  · subst j
    obtain ⟨l,h⟩ := exists_ne i
    have e := law.one m (a-q) b (by omega) hb (shear C i l) (s.axes X hx l i) (s.axes Y hy i i)
    have f := s.mixed (shear C i l) _ (s.axes X hx l i)
    have g := s.mixed (shear C i l) _ (s.axes Y hy i i)
    rw [(shear_acts C i l (Ne.symm h) (X i)).1] at f e
    rw [(shear_acts C i l (Ne.symm h) (Y i)).2] at g e
    have a' := S.add_mem f (s.axes X hx i i)
    rw [sub_add_cancel] at a'
    rw [show q+(a-q)=a from by omega,map_sub,LinearMap.sub_apply,
      law.cross s m a b (by omega) hb l i h a' (s.axes Y hy i i),
      law.cross s m (a-q) (q+b) (by omega) (by omega) l i h (s.axes X hx l i) g,
      zero_sub,neg_zero,neg_eq_zero] at e
    exact e
  · exact law.cross s m a b (by omega) hb i j hij (s.axes X hx i i) (s.axes Y hy j j)

end RestrictedLaw
end
end HaefligerThurston.WeightedCE

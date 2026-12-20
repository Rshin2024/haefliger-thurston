import HigherRealOrdered

/-! Coordinate polynomials and Laurent coefficients for normal
differential symbols. In the non-anchor slots the polynomial variables
are displacements from the right anchor coordinate. -/
noncomputable section
namespace HaefligerThurston.Pinned
open Module MvPolynomial

variable {B D : Type} [CommRing B] [Algebra ℚ B] [CommRing D] [Algebra ℚ D]

def rational (g : B →+* D) : B →ₐ[ℚ] D where
  toRingHom := g
  commutes' r := DFunLike.congr_fun
    (Subsingleton.elim (g.comp (algebraMap ℚ B)) (algebraMap ℚ D)) r

namespace Laurent

variable {R J : Type} [Fintype J]

def s (J : Type) [Fintype J] (a : R) : Scalars R J :=
  algebraMap (PolynomialRing R J) (Scalars R J) (X (.inl a))

lemma induction (P : Scalars R J → Prop)
    (hq : ∀ r : ℚ, P (algebraMap ℚ _ r)) (ha : ∀ a b, P a → P b → P (a+b))
    (hm : ∀ a b, P a → P b → P (a*b)) (hs : ∀ a, P (s J a))
    (ht : ∀ c, P (tau R J c)) (hi : ∀ c, P (↑(tau R J c)⁻¹)) (x : Scalars R J) : P x := by
  have hp (p : PolynomialRing R J) : P (algebraMap _ _ p) := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      have h := hq c
      rw [IsScalarTower.algebraMap_apply ℚ (PolynomialRing R J) (Scalars R J)] at h
      exact h
    | add p q h k => rw [map_add];exact ha _ _ h k
    | mul_X p a h =>
      rw [map_mul]
      apply hm _ _ h
      cases a with
      | inl r => exact hs r
      | inr j => rw [←tau_value];exact ht j
  let inv := ∏ c, (↑(tau R J c)⁻¹ : Scalars R J)
  have h1 : P 1 := by simpa using hq 1
  have hinv : P inv := by
    classical
    have hh (s : Finset (Option J)) : P (∏ c ∈ s, (↑(tau R J c)⁻¹ : Scalars R J)) := by
      induction s using Finset.induction_on with
      | empty => simpa using h1
      | @insert c s hc h => rw [Finset.prod_insert hc];exact hm _ _ (hi c) h
    exact hh _
  have hpow (n : ℕ) : P (inv^n) := by
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ];exact hm _ _ ih hinv
  obtain ⟨n,a,e⟩ := IsLocalization.Away.surj (denominator R J) x
  have hu : algebraMap _ (Scalars R J) (denominator R J) * inv = 1 := by
    have e : algebraMap (PolynomialRing R J) (Scalars R J) (denominator R J) =
        ∏ c, (tau R J c : Scalars R J) := by
      simp only [tau_value]
      exact map_prod (algebraMap (PolynomialRing R J) (Scalars R J))
        (fun c : Option J => (X (.inr c) : PolynomialRing R J)) Finset.univ
    rw [e]
    unfold inv
    rw [←Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun c _ => Units.mul_inv _
  have f := hm _ _ (hp a) (hpow n)
  rw [←e,mul_assoc,←mul_pow,hu,one_pow,mul_one] at f
  exact f

variable (X₀ : R → B) (T : Option J → Bˣ)

def onPolynomial : PolynomialRing R J →ₐ[ℚ] B :=
  aeval (Sum.elim X₀ (fun j => (T j : B)))

lemma invert : IsUnit (onPolynomial X₀ T (denominator R J)) := by
  rw [denominator,map_prod]
  refine IsUnit.prod_iff.mpr fun c _ => ?_
  rw [onPolynomial,aeval_X,Sum.elim_inr]
  exact (T c).isUnit

def specialize : Scalars R J →ₐ[ℚ] B :=
  rational (IsLocalization.Away.lift (denominator R J)
    (g:=(onPolynomial X₀ T).toRingHom) (invert X₀ T))

lemma specialize_base (p : PolynomialRing R J) :
    specialize X₀ T (algebraMap _ _ p) = onPolynomial X₀ T p :=
  IsLocalization.Away.lift_eq (denominator R J) (g:=(onPolynomial X₀ T).toRingHom)
    (invert X₀ T) p

lemma specialize_s (a : R) : specialize X₀ T (s J a) = X₀ a := by
  rw [s,specialize_base,onPolynomial,aeval_X,Sum.elim_inl]

lemma specialize_tau (c : Option J) : specialize X₀ T (tau R J c) = T c := by
  rw [tau_value,specialize_base,onPolynomial,aeval_X,Sum.elim_inr]

end Laurent

namespace Universal
open Laurent
variable {R J : Type} [Fintype J]

abbrev Coord (R J : Type) := Option J × R
abbrev Base (R J : Type) [Fintype J] := MvPolynomial (J × R) (Scalars R J)
abbrev Symbol (R J : Type) [Fintype J] := MvPolynomial (Coord R J) (Base R J)

def position : Coord R J → Base R J
  | (none,a) => C (s J a)
  | (some c,a) => C (s J a) + X (c,a)

def time (R : Type) (c : Option J) : (Base R J)ˣ :=
  Units.map (C : Scalars R J →+* Base R J).toMonoidHom (tau R J c)

private lemma negative_mul (d : D) : algebraMap ℚ D (-1) * d = -d := by simp

lemma generate (P : Base R J → Prop)
    (hq : ∀ r : ℚ, P (algebraMap ℚ _ r))
    (ha : ∀ a b, P a → P b → P (a+b))
    (hm : ∀ a b, P a → P b → P (a*b)) (hx : ∀ a, P (position a))
    (ht : ∀ c : Option J, P (time R c)) (hi : ∀ c : Option J, P (↑(time R c)⁻¹)) (x : Base R J) : P x := by
  have hn (a : Base R J) (h : P a) : P (-a) := by
    have ha := hm _ _ (hq (-1)) h
    exact negative_mul a ▸ ha
  induction x using MvPolynomial.induction_on with
  | C c =>
    apply Laurent.induction (fun a => P (C a)) _ _ _ (fun j => hx (none,j)) ht hi c
    · intro r
      have h := hq r
      rw [IsScalarTower.algebraMap_apply ℚ (Scalars R J) (Base R J)] at h
      exact h
    · intro a b f g;rw [map_add];exact ha _ _ f g
    · intro a b f g;rw [map_mul];exact hm _ _ f g
  | add a b f g => exact ha _ _ f g
  | mul_X p j hp =>
    obtain ⟨c,a⟩ := j
    apply hm _ _ hp
    have he := ha _ _ (hx (some c,a)) (hn _ (hx (none,a)))
    simpa only [position,add_comm (C (s J a)) (X (c,a)),add_assoc,add_neg_cancel,add_zero] using he

def evaluateBase (x : Coord R J → B) (t : Option J → Bˣ) : Base R J →ₐ[ℚ] B :=
  rational (eval₂Hom (specialize (fun j => x (none,j)) t).toRingHom
    (fun l => x (some l.1,l.2) - x (none,l.2)))

lemma evaluateBase_C (x : Coord R J → B) (t : Option J → Bˣ) (a : Scalars R J) :
    evaluateBase x t (C a) = specialize (fun j => x (none,j)) t a := eval₂Hom_C _ _ _

lemma evaluateBase_position (x : Coord R J → B) (t : Option J → Bˣ) (j : Coord R J) :
    evaluateBase x t (position j) = x j := by
  rcases j with ⟨_|c,a⟩
  · rw [position,evaluateBase_C,specialize_s]
  · rw [position,map_add,evaluateBase_C,specialize_s]
    have e : evaluateBase x t (X (c,a)) = x (some c,a) - x (none,a) := eval₂Hom_X' _ _ _
    rw [e,add_sub_cancel]

lemma evaluateBase_time (x : Coord R J → B) (t : Option J → Bˣ) (c : Option J) :
    evaluateBase x t (time R c) = t c :=
  (evaluateBase_C x t (tau R J c)).trans (specialize_tau _ _ _)

end Universal
end HaefligerThurston.Pinned

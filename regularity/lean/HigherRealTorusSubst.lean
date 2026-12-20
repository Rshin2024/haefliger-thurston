import HigherRealTorusEncode

/-! Time-dependent substitutions of actual periodic jet polynomials.
The translation action fixes time and intertwines every total derivative. -/

noncomputable section
namespace HaefligerThurston.TorusJets
open Smooth Prefix.Phase Evaluation Polynomial

variable {ι J K T : Type} [Fintype ι] [DecidableEq ι] {b : Frame ι}

@[reducible] def coeffRing (ι J : Type) [Fintype ι] : CommRing (A ι J) :=
  @AddMonoidAlgebra.commRing (Fun ι) (Vars ι J →₀ ℕ) _ _
attribute [local instance] coeffRing

abbrev Coeff (ι J : Type) [Fintype ι] := Polynomial (A ι J)
abbrev PD (ι J : Type) [Fintype ι] [DecidableEq ι] := Poly.poly (D ι J)

def shiftP (v : Space ι) : Coeff ι J →+* Coeff ι J := Polynomial.mapRingHom (shift v)
def Per (b : Frame ι) (f : Coeff ι J) := ∀ v : Lattice b, shiftP v.val f = f

omit [DecidableEq ι] in
lemma per_iff (f : Coeff ι J) : Per b f ↔ ∀ n, Fixed b (f.coeff n) := by
  have e (v : Space ι) (n : ℕ) : (shiftP v f).coeff n = shift v (f.coeff n) := coeff_map _ _
  constructor
  · intro h n v;rw [← e,h]
  · intro h v;apply Polynomial.ext;intro n;rw [e,h]

omit [DecidableEq ι] in
lemma shiftP_X (v : Space ι) : shiftP v (X : Coeff ι J) = X := map_X _
omit [DecidableEq ι] in
lemma shiftP_C (v : Space ι) (a : A ι J) : shiftP v (C a) = C (shift v a) := map_C _

lemma shiftP_d (v : Space ι) (i : ι) (f : Coeff ι J) :
    shiftP v ((PD ι J).d i f) = (PD ι J).d i (shiftP v f) := by
  change shiftP v (Poly.derive ((D ι J).d i) f) = Poly.derive ((D ι J).d i) (shiftP v f)
  induction f using Polynomial.induction_on' with
  | add _ _ a b => simp only [map_add,a,b]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,Poly.derive_term,map_mul,map_mul,
      shiftP_C,shiftP_C,map_pow,shiftP_X,Poly.derive_term,shift_d]

lemma Per.multi {f : Coeff ι J} (hf : Per b f) (α : ι → ℕ) :
    Per b (Evaluation.multi (PD ι J) α f) := by
  unfold Evaluation.multi
  induction directions α Finset.univ.toList with
  | nil => exact hf
  | cons i l ih => intro v;rw [partials,shiftP_d,ih]

def baseJet (ι J : Type) [Fintype ι] [DecidableEq ι] :
    DiffMap (Smooth.chart ι) (D ι J) where
  hom := MvPolynomial.C
  d _ _ := (Jets.extend_C _ _ _).symm
  coord _ := rfl

def base (ι J : Type) [Fintype ι] [DecidableEq ι] : DiffMap (Smooth.chart ι) (PD ι J) :=
  (Poly.embed (D ι J)).comp (baseJet ι J)

def subst (v : J → Coeff ι K) : DiffMap (PD ι J) (PD ι K) :=
  Poly.extend (substitute (base ι K) v) (Poly.flat (D ι K))

lemma subst_C (v : J → Coeff ι K) (a : A ι J) :
    (subst v).hom (C a) = (substitute (base ι K) v).hom a := Poly.extend_C _ _ _
lemma subst_X (v : J → Coeff ι K) : (subst v).hom X = X := Poly.extend_X _ _

lemma subst_base (v : J → Coeff ι K) : (subst v).comp (base ι J) = base ι K := by
  have e : ((subst v).comp (base ι J)).hom = (base ι K).hom := by
    apply RingHom.ext
    intro a
    change (subst v).hom (C (MvPolynomial.C a)) = _
    rw [subst_C,substitute_C]
  exact DiffMap.mk.injEq _ _ _ _ _ _ |>.mpr e

lemma subst_comp (w : K → Coeff ι T) (v : J → Coeff ι K) :
    (subst w).hom.comp (subst v).hom = (subst ((subst w).hom ∘ v)).hom := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,subst_C,subst_C]
    have h := Evaluation.chain (base ι K) (subst w) v
    rw [subst_base] at h
    exact DFunLike.congr_fun h a
  · rw [RingHom.comp_apply,subst_X,subst_X,subst_X]

lemma shift_subst (x : Lattice b) {v : J → Coeff ι K} (h : ∀ i, Per b (v i)) :
    (shiftP x.val).comp (subst v).hom = (subst v).hom.comp (shiftP x.val) := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply,RingHom.comp_apply,subst_C,shiftP_C,subst_C]
    induction a using MvPolynomial.induction_on with
    | C a =>
      rw [substitute_C,shift_C,substitute_C]
      change shiftP x.val (C (MvPolynomial.C a)) = C (MvPolynomial.C (shiftSmooth x.val a))
      rw [shiftP_C,shift_C]
    | add _ _ i j => simp only [map_add,i,j]
    | mul_X _ a i =>
      simp only [map_mul,shift_X,substitute_X,i,(h a.1).multi a.2 x]
  · rw [RingHom.comp_apply,RingHom.comp_apply,subst_X,shiftP_X,shiftP_X,subst_X]

lemma Per.subst {f : Coeff ι J} (hf : Per b f) {v : J → Coeff ι K} (h : ∀ i, Per b (v i)) :
    Per b ((TorusJets.subst v).hom f) := by
  intro x
  rw [← RingHom.comp_apply,shift_subst x h,RingHom.comp_apply,hf]

lemma subst_close {v w : J → Coeff ι K} {n : ℕ} (h : Close X n v w)
    (p : Coeff ι J) : Cong X n ((subst v).hom p) ((subst w).hom p) := by
  induction p using Polynomial.induction_on' with
  | add _ _ i j => rw [RingHom.map_add,RingHom.map_add];exact i.add j
  | monomial k x =>
    rw [← C_mul_X_pow_eq_monomial,RingHom.map_mul,RingHom.map_mul,
      RingHom.map_pow,RingHom.map_pow,subst_X,subst_X,subst_C,subst_C]
    exact (eval_close (base ι K) (Poly.flat (D ι K)) h x).mul (Cong.refl _ _ _)

lemma subst_cong (v : J → Coeff ι K) {f g : Coeff ι J} {n : ℕ}
    (h : Cong X n f g) : Cong X n ((subst v).hom f) ((subst v).hom g) := by
  have e := h.map (subst v).hom
  rwa [subst_X] at e

end HaefligerThurston.TorusJets

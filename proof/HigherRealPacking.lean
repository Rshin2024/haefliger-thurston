import HigherRealRegular

/-!
# Separating the constant direction labels from ordinary symbols

The polynomial variables used by the universal complex are grouped as
a tensor product. A scalar normal symbol uses no direction variable.
Extraction evaluates each direction column at the indicated basis vector.
-/

noncomputable section
namespace HaefligerThurston.Pinned.Pack
open Module MvPolynomial Universal
open scoped TensorProduct

abbrev Direction (R J : Type) := Option J → R
abbrev B (R J A : Type) [CommRing A] := MvPolynomial (J × R) A
abbrev H (R J A : Type) [CommRing A] := MvPolynomial (Coord R J) (B R J A)
abbrev P (R J A : Type) [CommRing A] := MvPolynomial R A ⊗[A] Coeff R J A

variable {R J A : Type} [CommRing A]

def eta : MvPolynomial R A →ₐ[A] P R J A := Algebra.TensorProduct.includeLeft
def base : Coeff R J A →ₐ[A] P R J A := Algebra.TensorProduct.includeRight

def input : B R J A →ₐ[A] P R J A :=
  base.comp (rename fun j => y j.1 j.2)

def symbol : Coord R J → P R J A
  | (none,a) => eta (R:=R) (J:=J) (A:=A) (X a)
  | (some c,a) => base (R:=R) (J:=J) (A:=A) (X (u c a))

def embed : H R J A →ₐ[A] P R J A where
  toRingHom := eval₂Hom (input (R:=R) (J:=J) (A:=A)).toRingHom symbol
  commutes' c := by
    rw [IsScalarTower.algebraMap_apply A (B R J A) (H R J A),MvPolynomial.algebraMap_eq]
    exact (eval₂Hom_C (input (R:=R) (J:=J) (A:=A)).toRingHom symbol _).trans
      (AlgHom.commutes _ _)

lemma eta_apply (p : MvPolynomial R A) :
    eta (J:=J) (R:=R) (A:=A) p = p ⊗ₜ[A] (1 : Coeff R J A) := rfl
lemma base_apply (p : Coeff R J A) :
    base (R:=R) (J:=J) (A:=A) p = (1 : MvPolynomial R A) ⊗ₜ[A] p := rfl

lemma input_X (c : J) (a : R) :
    input (R:=R) (J:=J) (A:=A) (X (c,a)) = base (R:=R) (J:=J) (A:=A) (X (y c a)) := by
  rw [input,AlgHom.comp_apply,rename_X]

lemma input_C (s : A) :
    input (R:=R) (J:=J) (A:=A) (C s) = algebraMap A (P R J A) s :=
  AlgHom.commutes _ _

lemma embed_C (p : B R J A) :
    embed (R:=R) (J:=J) (A:=A) (C p) = input (R:=R) (J:=J) (A:=A) p :=
  eval₂Hom_C _ _ _

lemma embed_X (i : Coord R J) :
    embed (R:=R) (J:=J) (A:=A) (X i) = symbol i := eval₂Hom_X' _ _ _

variable [DecidableEq R] (κ : Direction R J)

def readEta : MvPolynomial R A →ₐ[A] H R J A :=
  aeval fun a => X (none,a)

def readVar : CoeffVar R J → H R J A
  | (.inl c,a) => C (X (c,a))
  | (.inr (.inl c),a) => X (some c,a)
  | (.inr (.inr c),a) => if κ c = a then 1 else 0

def readBase : Coeff R J A →ₐ[A] H R J A := aeval (readVar κ)

def read : P R J A →ₐ[A] H R J A :=
  Algebra.TensorProduct.lift readEta (readBase κ) (fun _ _ => Commute.all _ _)

lemma read_pair (p : MvPolynomial R A) (q : Coeff R J A) :
    read κ (A:=A) (p ⊗ₜ[A] q) = readEta (R:=R) (J:=J) (A:=A) p * readBase κ (A:=A) q :=
  Algebra.TensorProduct.lift_tmul _ _ _ _ _

lemma read_eta (p : MvPolynomial R A) :
    read κ (A:=A) (eta (J:=J) (R:=R) (A:=A) p) = readEta (R:=R) (J:=J) (A:=A) p := by
  rw [eta_apply,read_pair,map_one,mul_one]

lemma read_base (p : Coeff R J A) :
    read κ (A:=A) (base (R:=R) (J:=J) (A:=A) p) = readBase κ (A:=A) p := by
  rw [base_apply,read_pair,map_one,one_mul]

lemma read_input (p : B R J A) :
    read κ (A:=A) (input (R:=R) (J:=J) (A:=A) p) = C p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [input_C,AlgHom.commutes,IsScalarTower.algebraMap_apply A (B R J A) (H R J A)]
    rfl
  | add p q hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p x hp =>
    obtain ⟨c,a⟩ := x
    rw [map_mul,map_mul,hp,input_X,read_base,readBase,aeval_X,map_mul]
    rfl

lemma read_symbol (d : Coord R J) : read κ (A:=A) (symbol d) = X d := by
  rcases d with ⟨_|c,a⟩
  · rw [symbol,read_eta,readEta,aeval_X]
  · rw [symbol,read_base,readBase,aeval_X];rfl

lemma read_embed (p : H R J A) : read κ (A:=A) (embed (R:=R) (J:=J) (A:=A) p) = p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [embed_C,read_input]
  | add _ _ h k => rw [map_add,map_add,h,k]
  | mul_X _ _ h => rw [map_mul,map_mul,h,embed_X,read_symbol]

variable [Fintype J]

def marker (κ : Direction R J) : Coeff R J A := ∏ c : Option J, X (m c (κ c))
def tag (κ : Direction R J) : P R J A := base (R:=R) (J:=J) (A:=A) (marker κ)

lemma read_tag (d : Direction R J) :
    read κ (A:=A) (tag d) = if κ=d then 1 else 0 := by
  rw [tag,read_base,marker,map_prod]
  simp only [readBase,aeval_X,m,readVar]
  by_cases h : κ=d
  · subst d;simp
  · obtain ⟨c,hc⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h,Finset.prod_eq_zero (Finset.mem_univ c) (ite_eq_right hc)]

end HaefligerThurston.Pinned.Pack

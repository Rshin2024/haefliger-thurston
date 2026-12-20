import HigherRealWeyl

/-! Evaluation of all pinned polynomial vector fields in the Weyl cells. -/
noncomputable section
namespace HaefligerThurston.Pinned
open Module MvPolynomial
open scoped IsMulCommutative

variable {A E I : Type} [CommRing A] [Ring E] [Algebra A E]

/-- Polynomial evaluation in a possibly noncommutative algebra at a
commuting tuple. -/
def evaluate (v : I → E) (h : ∀ a b, Commute (v a) (v b)) :
    MvPolynomial I A →ₐ[A] E := by
  let T := Algebra.adjoin A (Set.range v)
  letI : IsMulCommutative T := Algebra.isMulCommutative_adjoin A (by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact (h a b).eq)
  exact T.val.comp (aeval fun i => (⟨v i,Algebra.subset_adjoin (Set.mem_range_self i)⟩ : T))

lemma evaluate_X (v : I → E) (h : ∀ a b, Commute (v a) (v b)) (i : I) :
    evaluate (A:=A) v h (X i) = v i := by
  let : IsMulCommutative (Algebra.adjoin A (Set.range v)) := Algebra.isMulCommutative_adjoin A (by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact (h a b).eq)
  unfold evaluate
  rw [AlgHom.comp_apply,aeval_X]
  rfl

namespace Ops
variable {R J : Type} (τ : Option J → Aˣ)

def Y : Option J → R → Ops R J A
  | none,_ => 0
  | some c,a => leftY c a

def U : Option J → R → Ops R J A
  | none,_ => 0
  | some c,a => leftD c a

def L : Option J → Scalar R A →ₐ[A] Ops R J A
  | none => (Algebra.ofId A _).comp (atOrigin (τ none : A))
  | some c => (evaluate (leftY c) (leftYY c c)).comp (atTime (τ (some c) : A))

lemma L_C (c : Option J) (s : A) :
    L τ c (C s : Scalar R A) = algebraMap A (Ops R J A) s :=
  AlgHom.commutes _ _

lemma L_t (c : Option J) :
    L τ c (X none : Scalar R A) = algebraMap A (Ops R J A) (τ c : A) := by
  cases c
  · simp [L,atOrigin]
  · simp only [L,AlgHom.comp_apply,atTime,aeval_X]
    exact AlgHom.commutes _ _

lemma L_x (c : Option J) (a : R) :
    L τ c (X (some a)) = Y (A:=A) c a := by
  cases c <;> simp [L,Y,atOrigin,atTime,evaluate_X]

lemma L_pinned (f : K R (τ none : A)) (a : R) : L τ none (f.val a) = 0 := by
  rw [L,AlgHom.comp_apply,f.origin,map_zero]

lemma commute_L {W : Ops R J A} {c : Option J} (h : ∀ a, Commute W (Y c a))
    (p : Scalar R A) : Commute W (L τ c p) := by
  induction p using MvPolynomial.induction_on with
  | C t => rw [L_C];exact (Algebra.commutes _ _).symm
  | add p q hp hq => rw [map_add];exact hp.add_right hq
  | mul_X p x hp =>
    rw [map_mul]
    apply hp.mul_right
    cases x
    · rw [L_t];exact (Algebra.commutes _ _).symm
    · rw [L_x];exact h _

lemma UL (c : J) (a : R) (p : Scalar R A) :
    leftD c a * L τ (some c) p =
      L τ (some c) (pderiv (some a) p) + L τ (some c) p * leftD c a := by
  classical
  induction p using MvPolynomial.induction_on with
  | C s => rw [pderiv_C,map_zero,zero_add,L_C,Algebra.commutes]
  | add p q hp hq => simp only [map_add,mul_add,add_mul,hp,hq];abel
  | mul_X p x hp =>
    have hx : leftD c a * L τ (some c) (X x) =
        L τ (some c) (pderiv (some a) (X x)) + L τ (some c) (X x) * leftD c a := by
      cases x with
      | none => rw [pderiv_X_of_ne (by simp),map_zero,zero_add,L_t,Algebra.commutes]
      | some b =>
        by_cases h : a=b
        · subst b
          rw [pderiv_X_self,map_one,L_x,Y,leftDY_same,add_comm]
        · rw [pderiv_X_of_ne (by simp [Ne.symm h]),map_zero,zero_add,L_x,Y]
          exact (leftDY (by simp [u,h])).eq
    rw [map_mul,←mul_assoc,hp,add_mul,mul_assoc (L τ (some c) p),hx,pderiv_mul,
      map_add,map_mul,map_mul,mul_add,add_assoc,←mul_assoc]

variable [Fintype R] [DecidableEq R]

omit [DecidableEq R] in
lemma TL (c : Option J) (f : K R (τ none : A)) (p : Scalar R A) :
    (∑ a, L τ c (f.val a) * U c a) * L τ c p -
      L τ c p * (∑ a, L τ c (f.val a) * U c a) =
      L τ c (transport f.val p) := by
  cases c with
  | none => simp [U,transport,map_sum,L_pinned]
  | some c =>
    simp only [Finset.sum_mul,Finset.mul_sum,←Finset.sum_sub_distrib,transport,map_sum,map_mul,U]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc,UL,mul_add,←mul_assoc,←mul_assoc,
      ←map_mul (L τ _) p,mul_comm p,map_mul,add_sub_cancel_right]

def cell (c : Option J) : Cell R (τ none : A) (Coeff R J A) where
  L := L τ c
  U := U c
  B := marker c
  UU a b := by cases c <;> simp [U,leftDD,Commute.refl]
  BU i j a := by cases c <;> simp [U,marker_leftD]
  BL i j p := commute_L τ (fun a => by cases c <;> simp [Y,marker_leftY]) p
  BB := marker_bracket c
  TL := TL τ c

end Ops
end HaefligerThurston.Pinned

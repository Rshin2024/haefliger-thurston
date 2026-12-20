import HigherRealPackBasis

/-! The action on a direction component. Derivative symbols in a single
cell are independent of the other cells. Direction operators act by
replacing exactly one entry of the direction tuple. -/

noncomputable section
namespace HaefligerThurston.Pinned.Pack
open Module MvPolynomial Universal
open scoped TensorProduct

variable {R J A : Type} [CommRing A] [DecidableEq R] (κ : Direction R J)

omit [DecidableEq R] in
lemma readEta_X (a : R) :
    readEta (R:=R) (J:=J) (A:=A) (X a) = X (none,a) := aeval_X _ _

lemma readBase_X (x : CoeffVar R J) : readBase (A:=A) κ (X x) = readVar κ x := aeval_X _ _

lemma d_readEta (a : R) (p : MvPolynomial R A) :
    pderiv (none,a) (readEta (R:=R) (J:=J) (A:=A) p) =
      readEta (R:=R) (J:=J) (A:=A) (pderiv a p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    have e : readEta (R:=R) (J:=J) (A:=A) (C c) = C (C c) := aeval_C _ _
    rw [e,pderiv_C,pderiv_C,map_zero]
  | add p q h k => simp only [map_add,h,k]
  | mul_X p i h =>
    have e : pderiv (none,a) (X (none,i) : H R J A) =
        readEta (R:=R) (J:=J) (A:=A) (pderiv a (X i)) := by
      classical
      by_cases hi : i=a
      · subst i;rw [pderiv_X_self,pderiv_X_self,map_one]
      · rw [pderiv_X_of_ne (by simp [hi]),pderiv_X_of_ne hi,map_zero]
    rw [map_mul,pderiv_mul,h,readEta_X,e,pderiv_mul,map_add,map_mul,map_mul,readEta_X]

omit [DecidableEq R] in
lemma d_readEta_other (c : J) (a : R) (p : MvPolynomial R A) :
    pderiv (some c,a) (readEta (R:=R) (J:=J) (A:=A) p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C t =>
    have e : readEta (R:=R) (J:=J) (A:=A) (C t) = C (C t) := aeval_C _ _
    rw [e,pderiv_C]
  | add p q h k => rw [map_add,map_add,h,k,zero_add]
  | mul_X p i h =>
    rw [map_mul,pderiv_mul,h,zero_mul,readEta_X,pderiv_X_of_ne (by simp),mul_zero,zero_add]

lemma d_readBase (c : J) (a : R) (p : Coeff R J A) :
    pderiv (some c,a) (readBase (A:=A) κ p) =
      readBase (A:=A) κ (pderiv (u c a) p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C t =>
    have e : readBase (A:=A) κ (C t) = C (C t) := aeval_C _ _
    rw [e,pderiv_C,pderiv_C,map_zero]
  | add p q h k => simp only [map_add,h,k]
  | mul_X p i h =>
    have e : pderiv (some c,a) (readBase (A:=A) κ (X i)) =
        readBase (A:=A) κ (pderiv (u c a) (X i)) := by
      rw [readBase_X]
      rcases i with ⟨b,t⟩
      rcases b with b|(b|b)
      · simp [u,readVar]
      · by_cases h' : c=b ∧ a=t
        · obtain ⟨rfl,rfl⟩ := h';simp [readVar,u]
        · simp [readVar,u,pderiv_X,h',eq_comm]
      · by_cases h' : κ b=t <;> simp [readVar,u,h']
    rw [map_mul,pderiv_mul,h,e,pderiv_mul,map_add,map_mul,map_mul]

lemma d_readBase_anchor (a : R) (p : Coeff R J A) :
    pderiv (none,a) (readBase (A:=A) κ p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C t =>
    have e : readBase (A:=A) κ (C t) = C (C t) := aeval_C _ _
    rw [e,pderiv_C]
  | add p q h k => rw [map_add,map_add,h,k,zero_add]
  | mul_X p i h =>
    rw [map_mul,pderiv_mul,h,zero_mul,zero_add,readBase_X]
    rcases i with ⟨b,t⟩
    rcases b with b|(b|b)
    · simp [readVar]
    · simp [readVar]
    · by_cases h' : κ b=t <;> simp [readVar,h']

lemma read_plain (ν : Direction R J) (e : CoeffVar R J →₀ ℕ) (c : A) :
    readBase κ (A:=A) (monomial (scalarPart e) c) =
    readBase ν (A:=A) (monomial (scalarPart e) c) := by
  obtain ⟨p,hp⟩ := in_range_monomial e c
  change embed (R:=R) (J:=J) (A:=A) p = _ at hp
  rw [←read_base,←read_base,←hp,read_embed,read_embed]

variable [Fintype J] [DecidableEq J] [Fintype R]

omit [Fintype R] [DecidableEq J] in
lemma read_marker (ν : Direction R J) :
    readBase (A:=A) κ (marker ν) = if κ=ν then 1 else 0 := by
  rw [←read_base]
  exact read_tag _ _

omit [Fintype R] [Fintype J] [DecidableEq R] in
lemma swap_test (ν : Direction R J) (c : Option J) (a b : R) :
    (b = ν c ∧ κ = Function.update ν c a) ↔
      (κ c = a ∧ Function.update κ c b = ν) := by
  constructor
  · rintro ⟨rfl,rfl⟩
    simp
  · rintro ⟨rfl,rfl⟩
    simp

lemma read_unit {τ : Option J → Aˣ} [CharZero A] [IsDomain A]
    (c : Option J) (a b : R) (v : Marked R τ) :
    readBase (A:=A) κ (Op.unit (m c a) (m c b) v.val) =
    if κ c = a then readBase (A:=A) (Function.update κ c b) v.val else 0 := by
  have he (e : CoeffVar R J →₀ ℕ) (h : ∀ t, Marked.weight t e = 1) (r : A) :
      readBase κ (A:=A) (Op.unit (m c a) (m c b) (monomial e r)) =
        if κ c = a then readBase (Function.update κ c b) (A:=A) (monomial e r) else 0 := by
    obtain ⟨ν,hν⟩ := mono_direction e h
    have hs : monomial e r = monomial (scalarPart e) r * marker ν := by
      change monomial e r = _ * ∏ d, monomial (Finsupp.single (m d (ν d)) 1) 1
      rw [←monomial_sum_one,monomial_mul_monomial,mul_one,←hν]
    have hd : pderiv (m c b) (monomial (scalarPart e) r) = 0 := by
      rw [pderiv_monomial,scalarPart_apply]
      simp [m,plain]
    rw [hs,Op.unit,End.mul_apply,Op.M_apply,Op.D_apply,pderiv_mul,hd,zero_mul,zero_add,
      mul_left_comm,marker_change,map_mul,map_mul,read_marker,read_plain κ (Function.update κ c b)]
    have e1 := swap_test κ ν c a b
    rw [apply_ite (readBase (A:=A) κ),read_marker,map_zero]
    simp only [mul_ite,mul_one,mul_zero,←ite_and,e1]
  rw [v.val.as_sum,map_sum,map_sum,map_sum]
  split
  · rename_i h
    exact Finset.sum_congr rfl fun e he' =>
      (he e ((Marked.linear_markers τ _).mp v.property _ he') _).trans (ite_eq_left h)
  · rename_i h
    exact Finset.sum_eq_zero fun e he' =>
      (he e ((Marked.linear_markers τ _).mp v.property _ he') _).trans (ite_eq_right h)

end HaefligerThurston.Pinned.Pack

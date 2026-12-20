import HigherRealDiagonal

/-!
# The moving current slots

The parameter at slot j is the actual polynomial f(t_j). The ambient
linear action on the polynomial of that field agrees with the full
adjoint bracket of the selected current before evaluation.
-/

noncomputable section
namespace HaefligerThurston.Pinned.Symbols
open Module MvPolynomial HigherReal

variable {R J A : Type} [CommRing A] {i k : ℕ} (j : Fin i)

def spatial : Scalar R A →ₐ[A] Symbols R J A i k :=
  (field j).comp (rename Sum.inl)

def standard (a : R) : Symbols R J A i k := X (.inl (.inr j),a)
def dual (a : R) : Symbols R J A i k := X (.inr (.inr j),a)

lemma spatial_X (x : Option R) :
    spatial (J:=J) (k:=k) (A:=A) j (X x) = place j (.inl x) := by
  rw [spatial,AlgHom.comp_apply,rename_X,field_X]

lemma spatial_C (x : A) :
    spatial (J:=J) (k:=k) (A:=A) (R:=R) j (C x) = C (C x) := by
  rw [spatial,AlgHom.comp_apply,rename_C,field_C]

lemma spatial_t :
    spatial (J:=J) (k:=k) (A:=A) (R:=R) j (X none) = C (X j) := spatial_X _ _

lemma spatial_x (a : R) :
    spatial (J:=J) (k:=k) (A:=A) j (X (some a)) = standard j a := spatial_X _ _

variable [Fintype J] (τ : Option J → Aˣ)

lemma spatial_selector :
    spatial (J:=J) (k:=k) (A:=A) (R:=R) j (selector τ) = C (parameters τ j) := by
  simp only [selector,parameters,map_sub,map_one,map_prod,map_mul,spatial_t,spatial_C]

variable [DecidableEq R]

lemma instant_standard (a b : R) (e : ℕ) (t : R) :
    infinitesimal (k:=k) τ a b e (standard j t) =
      C ((parameters τ j)^(e+1)) * (if b=t then standard j a else 0) := by
  unfold standard
  rw [instant_X]
  have hs : (fullShape J i k).std (.inl (.inr j)) = true := rfl
  have ho : (fullShape J i k).owner (.inl (.inr j)) = some j := rfl
  simp only [hs,ho,Profile.parameter,ite_true,C_mul']

lemma instant_dual (a b : R) (e : ℕ) (t : R) :
    infinitesimal (k:=k) τ a b e (dual j t) =
      C ((parameters τ j)^(e+1)) * (if a=t then -dual j b else 0) := by
  unfold dual
  rw [instant_X]
  have hs : (fullShape J i k).std (.inr (.inr j)) = false := rfl
  have ho : (fullShape J i k).owner (.inr (.inr j)) = some j := rfl
  simp only [hs,ho,Profile.parameter,Bool.false_eq_true,ite_false,C_mul']

lemma instant_spatial (a b : R) (e : ℕ) (p : Scalar R A) :
    infinitesimal (k:=k) τ a b e (spatial (A:=A) (J:=J) (k:=k) j p) =
      C ((parameters τ j)^(e+1)) * standard j a *
      spatial (A:=A) (J:=J) (k:=k) j (pderiv (some b) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [spatial_C,derivation_C,pderiv_C,map_zero,mul_zero]
  | add p q hp hq => simp only [map_add,hp,hq,mul_add]
  | mul_X p x hp =>
    have hx : infinitesimal (k:=k) τ a b e (spatial (A:=A) (J:=J) (k:=k) j (X x)) =
        C ((parameters τ j)^(e+1)) * standard j a *
        spatial (A:=A) (J:=J) (k:=k) j (pderiv (some b) (X x)) := by
      cases x with
      | none => rw [spatial_t,derivation_C,pderiv_X_of_ne (by simp),map_zero,mul_zero]
      | some t =>
        rw [spatial_x,instant_standard]
        by_cases h : b=t
        · subst t;rw [pderiv_X_self,map_one,mul_one,ite_eq_left rfl]
        · rw [pderiv_X_of_ne (by simp [Ne.symm h]),map_zero,mul_zero,ite_eq_right h,mul_zero]
    rw [map_mul,Derivation.leibniz,hp,hx,pderiv_mul,map_add,map_mul,map_mul,
      smul_eq_mul,smul_eq_mul]
    ring

variable [Fintype R]

omit [DecidableEq R] [Fintype J] in
lemma moving_eq (f : K R (τ none : A)) :
    moving (J:=J) (k:=k) (τ none) j f =
      ∑ a, spatial (A:=A) (J:=J) (k:=k) j (f.val a) * dual j a := by
  simp only [moving,mark_apply,LinearMap.comp_apply,AlgHom.toLinearMap_apply,map_sum,
    map_mul,field_X,spatial,AlgHom.comp_apply,place,dual]

omit [Fintype J] in
private lemma marker_product {B : Type} [CommRing B] (a b : R)
    (w y : B) (s d p : R → B) :
    (∑ t, (s t * (w * (if a=t then -d b else 0)) + d t * (w * y * p t))) =
    ∑ t, w * (y * p t - (if b=t then s a else 0)) * d t := by
  simp only [mul_sub,sub_mul,mul_ite,ite_mul,mul_zero,zero_mul,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [add_comm,sub_eq_add_neg]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · ring

lemma instant_moving (a b : R) (e : ℕ) (f : K R (τ none : A)) :
    infinitesimal (k:=k) τ a b e (moving (J:=J) (k:=k) (τ none) j f) =
      moving (J:=J) (k:=k) (τ none) j ⁅linear τ a b e,f⁆ := by
  rw [moving_eq,moving_eq,map_sum]
  simp only [Derivation.leibniz,smul_eq_mul,instant_spatial,instant_dual,
    linear_bracket,map_mul,map_pow,map_sub,spatial_selector,spatial_x]
  have he (t : R) :
      spatial (A:=A) (J:=J) (k:=k) j (if b=t then f.val a else 0) =
        if b=t then spatial (A:=A) (J:=J) (k:=k) j (f.val a) else 0 := by
    split <;> simp
  simp only [he]
  exact marker_product a b _ _ (fun t => spatial j (f.val t)) (dual j)
    (fun t => spatial j (pderiv (some b) (f.val t)))

omit [Fintype R] [DecidableEq R] [Fintype J] in
private lemma product_rule {B S V : Type} [CommRing S] [CommRing B] [Algebra S B]
    (d : Derivation S B B) (E : Fin i → V → B) (r : V → V)
    (h : ∀ j v, d (E j v) = E j (r v)) (f : Fin i → V) :
    d (∏ j, E j (f j)) = ∑ l, ∏ j, E j ((Function.update f l (r (f l))) j) := by
  rw [HigherReal.deriv_prod]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [h,←Finset.prod_erase_mul _ _ (Finset.mem_univ l),Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun t ht => by rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]

lemma instant_motion (a b : R) (e : ℕ) (f : Fin i → K R (τ none : A)) :
    infinitesimal (k:=k) τ a b e (motion (k:=k) τ f) =
      ∑ j : Fin i, motion (k:=k) τ (Function.update f j ⁅linear τ a b e,f j⁆) :=
  product_rule (S:=Params A i) (B:=Symbols R J A i k) (V:=K R (τ none : A))
    (infinitesimal τ a b e)
    (fun j v => moving (J:=J) (k:=k) (τ none) j v)
    (fun v => ⁅linear τ a b e,v⁆) (fun j v => instant_moving j τ a b e v) f

end HaefligerThurston.Pinned.Symbols

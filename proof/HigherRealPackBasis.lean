import HigherRealPackRange

/-! Reconstruction from the direction evaluations. A weight-one
monomial contains exactly one marker in each direction column. -/
noncomputable section
namespace HaefligerThurston.Pinned.Pack
open Module MvPolynomial Universal
open scoped TensorProduct

variable {R J A : Type} [CommRing A]

def plain : CoeffVar R J → Bool
  | (.inr (.inr _),_) => false
  | _ => true

def scalarPart (e : CoeffVar R J →₀ ℕ) := e.filter (fun x => plain x = true)

lemma scalarPart_apply (e : CoeffVar R J →₀ ℕ) (x : CoeffVar R J) :
    scalarPart e x = if plain x then e x else 0 := by
  by_cases h : plain x = true
  · exact (Finsupp.filter_apply_pos (fun t => plain t = true) e h).trans (ite_eq_left h).symm
  · exact (Finsupp.filter_apply_neg (fun t => plain t = true) e h).trans (ite_eq_right h).symm

lemma in_range_eta (p : MvPolynomial R A) :
    eta (A:=A) (R:=R) (J:=J) p ∈ (embed (A:=A) (R:=R) (J:=J)).range := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [show eta (A:=A) (R:=R) (J:=J) (C c) = algebraMap A _ c from AlgHom.commutes _ _]
    exact Subalgebra.algebraMap_mem _ _
  | add _ _ h k => rw [map_add];exact Subalgebra.add_mem _ h k
  | mul_X _ i h =>
    rw [map_mul]
    exact Subalgebra.mul_mem _ h ⟨X (none,i),embed_X _⟩

lemma in_range_plain (x : CoeffVar R J) (hx : plain x = true) :
    base (A:=A) (R:=R) (J:=J) (X x) ∈ (embed (A:=A) (R:=R) (J:=J)).range := by
  rcases x with ⟨c,a⟩
  rcases c with c|(c|c)
  · exact ⟨C (X (c,a)),by change embed (R:=R) (J:=J) (A:=A) (C (X (c,a))) = _;rw [embed_C,input_X];rfl⟩
  · exact ⟨X (some c,a),embed_X _⟩
  · exact False.elim (Bool.false_ne_true hx)

lemma in_range_monomial (e : CoeffVar R J →₀ ℕ) (c : A) :
    base (A:=A) (R:=R) (J:=J) (monomial (scalarPart e) c) ∈
      (embed (A:=A) (R:=R) (J:=J)).range := by
  classical
  rw [monomial_eq,map_mul,Finsupp.prod,map_prod]
  apply Subalgebra.mul_mem
  · rw [show base (A:=A) (R:=R) (J:=J) (C c) = algebraMap A _ c from AlgHom.commutes _ _]
    exact Subalgebra.algebraMap_mem _ _
  · apply Subalgebra.prod_mem
    intro x hx
    rw [map_pow]
    exact Subalgebra.pow_mem _ (in_range_plain x (by
      by_contra hn
      exact (Finsupp.mem_support_iff.mp hx) (by simp [scalarPart,hn]))) _

variable [Fintype R] [DecidableEq R]

lemma one_direction (e : R → ℕ) (h : ∑ a, e a = 1) :
    ∃ j, ∀ a, e a = if j=a then 1 else 0 := by
  have hp : ∃ j, e j ≠ 0 := by
    by_contra! hz
    simp only [hz,Finset.sum_const_zero] at h
    omega
  obtain ⟨j,hj⟩ := hp
  have he := Finset.sum_erase_add _ e (Finset.mem_univ j)
  rw [h] at he
  have hs : (∑ a ∈ Finset.univ.erase j, e a) = 0 := by omega
  refine ⟨j,fun a => ?_⟩
  by_cases ha : j=a
  · subst a;rw [ite_eq_left rfl];omega
  · rw [ite_eq_right ha]
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hs a
      (Finset.mem_erase.mpr ⟨Ne.symm ha,Finset.mem_univ _⟩)

variable [Fintype J] [DecidableEq J]

lemma mono_direction (e : CoeffVar R J →₀ ℕ)
    (h : ∀ c, Marked.weight c e = 1) :
    ∃ κ : Direction R J, e = scalarPart e + ∑ c, Finsupp.single (m c (κ c)) 1 := by
  choose κ hκ using fun c => one_direction (fun a => e (m c a)) (h c)
  refine ⟨κ,?_⟩
  ext ⟨c,a⟩
  rcases c with c|(c|c)
  · simp [scalarPart_apply,m,plain]
  · simp [scalarPart_apply,m,plain]
  · change e (m c a) = _
    rw [hκ]
    cases c <;> simp [scalarPart_apply,Finsupp.single_apply,m,plain,ite_and]

lemma tagged_monomial (p : MvPolynomial R A) (e : CoeffVar R J →₀ ℕ) (c : A)
    (h : ∀ d, Marked.weight d e = 1) :
    ∃ (κ : Direction R J) (q : H R J A),
      p ⊗ₜ[A] monomial e c = embed (R:=R) (J:=J) (A:=A) q * tag κ := by
  obtain ⟨κ,hκ⟩ := mono_direction e h
  have hs : monomial e c = monomial (scalarPart e) c * marker κ := by
    change monomial e c = _ * ∏ d, monomial (Finsupp.single (m d (κ d)) 1) 1
    rw [←monomial_sum_one,monomial_mul_monomial,mul_one,←hκ]
  obtain ⟨w,hw⟩ := in_range_eta (J:=J) p
  obtain ⟨v,hv⟩ := in_range_monomial e c
  change embed (R:=R) (J:=J) (A:=A) w = _ at hw
  change embed (R:=R) (J:=J) (A:=A) v = _ at hv
  refine ⟨κ,w*v,?_⟩
  rw [map_mul,hw,hv,mul_assoc,tag,←map_mul,←hs,eta_apply,base_apply,
    Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]

variable [IsDomain A] [CharZero A] (τ : Option J → Aˣ)

lemma reconstruct_pair (p : MvPolynomial R A) (v : Marked R τ) :
    ∃ s : Finset (CoeffVar R J →₀ ℕ), ∃ (κ : (j : ↥s) → Direction R J) (q : ↥s → H R J A),
      p ⊗ₜ[A] v.val =
        ∑ j : ↥s, embed (R:=R) (J:=J) (A:=A) (q j) * tag (κ j) := by
  let s := v.val.support
  choose κ q h using fun j : ↥s => tagged_monomial p j.val (coeff j.val v.val)
    ((Marked.linear_markers τ v.val).mp v.property j.val j.property)
  refine ⟨s,κ,q,?_⟩
  conv_lhs => rw [v.val.as_sum,TensorProduct.tmul_sum]
  rw [←Finset.sum_attach]
  exact Finset.sum_congr rfl fun j _ => h j

omit [DecidableEq R] [DecidableEq J] in
lemma injective : Function.Injective (forget (R:=R) τ) :=
  Function.LeftInverse.injective (recover τ)

lemma span_induction {P : Raised R τ → Prop}
    (tagged : ∀ (κ : Direction R J) (q : H R J A), P (bare τ κ q))
    (zero : P 0) (add : ∀ v w, P v → P w → P (v+w)) (v : Raised R τ) : P v := by
  induction v using TensorProduct.induction_on with
  | zero => exact zero
  | add v w h k => exact add v w h k
  | tmul p v =>
    obtain ⟨s,κ,q,h⟩ := reconstruct_pair τ p v
    have he : p ⊗ₜ[A] v = ∑ j, bare τ (κ j) (q j) := by
      apply injective τ
      rw [forget_pair,map_sum,h]
      exact Finset.sum_congr rfl fun j _ => (forget_bare τ _ _).symm
    rw [he]
    exact Finset.sum_induction _ _ (fun _ _ h k => add _ _ h k) zero
      (fun j _ => tagged _ _)

lemma reconstruct (v : Raised R τ) :
    ∑ κ, bare τ κ (component τ κ v) = v := by
  refine span_induction τ (P:=fun w => ∑ κ, bare τ κ (component τ κ w) = w) ?_ ?_ ?_ v
  · intro κ q
    rw [Finset.sum_eq_single κ]
    · rw [component_bare,ite_eq_left rfl]
    · intro d _ h;rw [component_bare,ite_eq_right h,map_zero]
    · simp
  · simp
  · intro v w h k;simp only [map_add,Finset.sum_add_distrib,h,k]

end HaefligerThurston.Pinned.Pack

import InterpProduct
import Mathlib.Algebra.Algebra.Prod
import Mathlib.Tactic.Ring

/-!
# The row and column polynomial calculation

The alphabet Γ parametrizes the matrices in the Lie algebra action. S contains
the family action paired with its character value. All variables, including
the powers substituted at each occurrence, are genuine polynomial variables.
-/
noncomputable section
namespace HaefligerThurston.Interpolation
open MvPolynomial

variable {k J P A Γ : Type} [Field k] [Fintype J] [Ring A] [Algebra k A]
    [Algebra (MvPolynomial J k) A]

def ContainsCurrents (S : Subalgebra k (A × k)) (g : Γ → Option J → A) (χ : Γ → k) :=
  ∀ x : Γ, ∀ e : ℕ, ((∑ j, (point k j)^(e+1) • g x j),χ x) ∈ S

def powerDiff (e : ℕ) (w : MvPolynomial J k) := w^e * (w * (w-1))

variable {S : Subalgebra k (A × k)} {g : Γ → Option J → A} {χ : Γ → k}

theorem mul_pair_zero {a b : A} (h : (a, (0:k)) ∈ S) (k' : (b,(0:k)) ∈ S) :
    (a*b,(0:k)) ∈ S := by
  simpa only [Prod.mk_mul_mk,zero_mul] using S.mul_mem h k'

theorem scale_pair_zero {a : A} (h : (a, (0:k)) ∈ S) (t : k) : (t • a,(0:k)) ∈ S := by
  simpa only [Prod.smul_mk,smul_zero] using S.smul_mem h t

theorem sum_pair_zero {I : Type} [Fintype I] {f : I → A}
    (h : ∀ i, (f i, (0:k)) ∈ S) : (∑ i, f i,(0:k)) ∈ S := by
  have eq : (∑ i, (f i, (0:k))) = ((∑ i, f i), 0) := by
    apply Prod.ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  rw [← eq]
  exact S.sum_mem fun i _ => h i

theorem ContainsCurrents.diff (h : ContainsCurrents S g χ) (x : Γ) (e : ℕ) :
    ((∑ j, powerDiff e (point k j) • g x j), (0 : k)) ∈ S := by
  have t := S.sub_mem (h x (e+1)) (h x e)
  rw [Prod.mk_sub_mk,sub_self,←Finset.sum_sub_distrib] at t
  have be (w : MvPolynomial J k) : powerDiff e w = w^(e+1+1)-w^(e+1) := by
    unfold powerDiff
    ring
  simpa only [be,sub_smul] using t

lemma list_pair_zero {f : P → A} (h : ∀ i, (f i,(0:k)) ∈ S)
    (l : List P) (hne : l ≠ []) : ((l.map f).prod,(0:k)) ∈ S := by
  induction l with
  | nil => exact False.elim (hne rfl)
  | cons i l ih =>
    by_cases e : l = []
    · subst l; simpa using h i
    · rw [List.map_cons,List.prod_cons]; exact mul_pair_zero (h i) (ih e)

variable [DecidableEq P] [Fintype P] [Nonempty P] [CharZero k]

def powers (e : P → ℕ) (a : P → Option J) (k : Type) [Field k] : MvPolynomial J k :=
  ∏ p, powerDiff (e p) (point k (a p))

theorem ContainsCurrents.monomials (h : ContainsCurrents S g χ) (x : P → Γ)
    (l : List P) (hl : l.Nodup) (cover : ∀ p, p ∈ l) (e : P → ℕ) :
    ((∑ a : P → Option J,
      powers e a k • (l.map fun p => g (x p) (a p)).prod), (0:k)) ∈ S := by
  let b := fun p j => powerDiff (e p) (point k j) • g (x p) j
  have hb : ∀ p, ((∑ j, b p j), (0:k)) ∈ S := fun p => h.diff (x p) (e p)
  have ne : l ≠ [] := by
    obtain ⟨p⟩ := ‹Nonempty P›
    intro t; have z := cover p; rw [t] at z; simp at z
  have m := list_pair_zero hb l ne
  rw [← assignment_product k b l hl cover] at m
  have hg (a : P → Option J) : (l.map fun i => b i (a i)).prod =
      powers e a k • (l.map fun p => g (x p) (a p)).prod :=
    scalar_product_full _ (fun p => powerDiff (e p) (point k (a p))) l hl cover
  simp_rw [hg] at m
  exact m

omit [Nonempty P] [CharZero k] [Fintype J] in
lemma powers_succ (e : P → ℕ) (a : P → Option J) (i : P) :
    powers (fun p => if i=p then e p+1 else e p) a k =
      point k (a i) * powers e a k := by
  have aux (p : P) : powerDiff (if i=p then e p+1 else e p) (point k (a p)) =
      (if i=p then point k (a p) else 1) * powerDiff (e p) (point k (a p)) := by
    split
    · simp only [powerDiff, pow_succ']; ring
    · rw [one_mul]
  simp only [powers,aux,Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ,ite_true]

variable [IsScalarTower k (MvPolynomial J k) A]

theorem ContainsCurrents.expand (h : ContainsCurrents S g χ) (x : P → Γ)
    (l : List P) (hl : l.Nodup) (cover : ∀ p, p ∈ l) (Q : MvPolynomial P k) :
    ((∑ a : P → Option J, (gate (point k ∘ a) * aeval (point k ∘ a) Q) •
          (l.map fun p => g (x p) (a p)).prod), (0:k)) ∈ S := by
  let w := fun a : P → Option J => (l.map fun p => g (x p) (a p)).prod
  have poly (R : MvPolynomial P k) (e : P → ℕ) :
      ((∑ a : P → Option J, (powers e a k * aeval (point k ∘ a) R) • w a), (0:k)) ∈ S := by
    induction R using MvPolynomial.induction_on generalizing e with
    | C u =>
      have hmul (v : MvPolynomial J k) (y : A) :
          (v * algebraMap k (MvPolynomial J k) u) • y = u • v • y := by
        rw [mul_comm, mul_smul, IsScalarTower.algebraMap_smul]
      simp_rw [aeval_C,hmul, ← Finset.smul_sum]
      exact scale_pair_zero (h.monomials x l hl cover e) u
    | add R T hr ht =>
      have a := S.add_mem (hr e) (ht e)
      simp only [map_add,mul_add,add_smul, Finset.sum_add_distrib]
      simpa only [Prod.mk_add_mk,add_zero] using a
    | mul_X R i ih =>
      have a := ih (fun p => if i=p then e p+1 else e p)
      simp_rw [powers_succ] at a
      simp only [map_mul,aeval_X,Function.comp_apply]
      simp_rw [mul_assoc, mul_comm (point k ( _ ))] at a
      simpa only [mul_assoc] using a
  simpa only [powers,powerDiff,pow_zero,one_mul,gate,Function.comp_apply,w]
    using poly Q (fun _ => 0)
end HaefligerThurston.Interpolation

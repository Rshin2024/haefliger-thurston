import PrefixGradedProduct
/-!
# Weighted polynomial closure

Good s a u means that the jth coefficient has spatial frequency weight
j+a. In particular the polynomial field obtained by factoring one T
out of the formal generator has weight one.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded
open Smooth Polynomial Finset
open scoped Topology ContDiff
variable {P ι : Type} [Fintype ι] [DecidableEq ι] {N a b : ℕ} {s : Parameters P ι N}

abbrev Poly (P ι : Type) [Fintype ι] := (Coeff P ι)[X]
abbrev V (P ι : Type) [Fintype ι] := ι → Poly P ι
abbrev source (P ι : Type) [Fintype ι] [DecidableEq ι] := Jets.family P (Smooth.chart ι)
abbrev formal (P ι : Type) [Fintype ι] [DecidableEq ι] :=
  Evaluation.Poly.poly (source P ι)

def Good (s : Parameters P ι N) (a : ℕ) (f : Poly P ι) :=
  ∀ j, Family s (j+a) (f.coeff j)

def Vector (s : Parameters P ι N) (a : ℕ) (U : V P ι) := ∀ i, Good s a (U i)

lemma derive_coeff {A : Type} [CommRing A] [Algebra ℚ A]
    (D : Derivation ℚ A A) (u : A[X]) (n : ℕ) :
    (Evaluation.Poly.derive D u).coeff n = D (u.coeff n) := by
  induction u using Polynomial.induction_on' with
  | add f g h k => rw [map_add,coeff_add,h,k,coeff_add,map_add]
  | monomial j c =>
    rw [←C_mul_X_pow_eq_monomial,Evaluation.Poly.derive_term,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · rfl
    · rw [map_zero]

namespace Good
variable {f g : Poly P ι}

omit [DecidableEq ι] in
lemma zero (s : Parameters P ι N) (a : ℕ) : Good s a 0 :=
  fun j => by rw [Polynomial.coeff_zero];exact Family.zero _ _

omit [DecidableEq ι] in
lemma add (u : Good s a f) (v : Good s a g) : Good s a (f+g) :=
  fun j => by rw [coeff_add];exact (u j).add (v j)

omit [DecidableEq ι] in
lemma sub (u : Good s a f) (v : Good s a g) : Good s a (f-g) :=
  fun j => by rw [coeff_sub];exact (u j).sub (v j)

omit [DecidableEq ι] in
lemma rat (u : Good s a f) (q : ℚ) : Good s a (q • f) :=
  fun j => by rw [coeff_smul];exact (u j).rat _

omit [DecidableEq ι] in
lemma sum {α : Type} {S : Finset α} {v : α → Poly P ι} (h : ∀ k ∈ S, Good s a (v k)) :
    Good s a (∑ k ∈ S, v k) :=
  fun j => by rw [finsetSum_coeff];exact Family.sum (fun k hk => h k hk j)

omit [DecidableEq ι] in
lemma constant {c : Coeff P ι} (h : Family s a c) : Good s a (C c) := by
  intro j;rw [coeff_C]
  split
  next hj => subst j;rw [zero_add];exact h
  · exact Family.zero _ _

omit [DecidableEq ι] in
lemma weight (n : ℕ) (u : Good s (n+a) f) : Good s a (X^n*f) := by
  intro j;rw [coeff_X_pow_mul']
  split
  next hj => rw [show j+a=j-n+(n+a) by omega];exact u _
  · exact Family.zero _ _

omit [DecidableEq ι] in
lemma shift (u : Good s (a+1) f) : Good s a (X*f) := by
  rw [←pow_one X]
  apply weight
  rwa [add_comm]

lemma mul (u : Good s a f) (v : Good s b g) : Good s (a+b) (f*g) := by
  intro j;rw [coeff_mul]
  apply Family.sum
  intro k hk
  have e := Finset.mem_antidiagonal.mp hk
  rw [show j+(a+b)=k.1+a+(k.2+b) by omega]
  exact (u k.1).mul (v k.2)

lemma deriv (u : Good s a f) (i : ι) : Good s a ((formal P ι).d i f) := by
  intro j
  change Family _ _ ((Evaluation.Poly.derive _ _).coeff j)
  rw [derive_coeff]
  exact (u j).deriv i

end Good

namespace Vector
variable {U W : V P ι}

omit [DecidableEq ι] in
lemma zero (s : Parameters P ι N) (a : ℕ) : Vector s a 0 := fun _ => Good.zero _ _

omit [DecidableEq ι] in
lemma add (u : Vector s a U) (v : Vector s a W) : Vector s a (U+W) :=
  fun i => (u i).add (v i)

omit [DecidableEq ι] in
lemma rat (u : Vector s a U) (q : ℚ) : Vector s a (q • U) := fun i => (u i).rat q

lemma act (u : Vector s a U) {f : Poly P ι} (v : Good s b f) :
    Good s (a+b) (HaefligerThurston.act (formal P ι) U f) :=
  Good.sum fun i _ => (u i).mul (v.deriv i)

lemma bracket (u : Vector s a U) (v : Vector s b W) :
    Vector s (a+b) (vfBracket (formal P ι) U W) := by
  intro i
  exact (u.act (v i)).sub (by rw [add_comm];exact v.act (u i))

lemma shifted (u : Vector s 1 U) (v : Vector s 1 W) :
    Vector s 1 ((X : Poly P ι) • vfBracket (formal P ι) U W) := fun i => ((u.bracket v) i).shift

end Vector
end HaefligerThurston.Prefix.Graded

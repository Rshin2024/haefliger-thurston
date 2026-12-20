import PrefixGradedNormalize
/-!
# Multiplication inputs as actual formal time polynomials

A single family of admissible grades gives one polynomial over the
product of the smooth coefficient algebras. Terms outside [1,N) are
irrelevant and need not be smooth.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded
open Smooth Polynomial Finset Torus
open scoped Topology ContDiff
variable {P ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} {s : Parameters P ι N}
  {X₁ : P → Jet ι}

open Classical in
def component (F : Torus.Field ι) (i : ι) : Fun ι :=
  if h : Regular F then h.coords i else 0

def inputs (N : ℕ) (X₁ : P → Jet ι) : V P ι := fun i =>
  ∑ j ∈ range (N-1), C (fun p => component (X₁ p (j+1)) i) * X^j

lemma component_apply {F : Torus.Field ι} (h : Regular F) (i : ι) (x : Space ι) :
    value x (component F i) = F x i := by
  rw [component,dite_eq_left h];rfl

lemma input_coeff (N : ℕ) (X₁ : P → Jet ι) (i : ι) (j : ℕ) :
    (inputs N X₁ i).coeff j =
      if j < N-1 then fun p => component (X₁ p (j+1)) i else 0 := by
  simp only [inputs,finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,mem_range]

lemma input_short (N : ℕ) (X₁ : P → Jet ι) :
    short (N-1) (inputs N X₁) = inputs N X₁ := by
  funext i
  apply Polynomial.ext;intro j
  rw [short,trunc_coeff,input_coeff]
  split <;> rfl

structure Inputs (s : Parameters P ι N) (X₁ : P → Jet ι) : Prop where
  controlled : ∀ p, Effective (s.t p) (s.H p) (s.h p) (s.R p) N (X₁ p)
  fixed : ∀ p a, a ∈ Ico 1 N → ∀ v ∈ s.sym p, Torus.Invariant v (X₁ p a)

namespace Inputs
variable (u : Inputs s X₁)
include u

lemma piece (p : P) (a : ℕ) (ha : a ∈ Ico 1 N) (i : ι) :
    Piece s p a (s.R p) (component (X₁ p a) i) := by
  have h := (u.controlled p).regular a ha
  have e : (component (X₁ p a) i).val = fun x => X₁ p a x i :=
    funext (component_apply h i)
  have eh : hat (component (X₁ p a) i) = modes (X₁ p a) i := by
    have he : lift (component (X₁ p a) i) = col (X₁ p a) i :=
      funext fun x => congrArg Complex.ofReal (component_apply h i x)
    rw [hat,he];rfl
  refine ⟨?_,?_,?_⟩
  · intro v x;rw [e];exact congrArg (fun y : Space ι => y i) (h.per v x)
  · intro v hv x;rw [e];exact congrArg (fun y : Space ι => y i) (u.fixed p a ha v hv x)
  · rw [eh];exact (u.controlled p).fits i a ha

lemma vector : Vector s 1 (inputs N X₁) := by
  intro i j;rw [input_coeff]
  split
  next hj => exact ⟨_,Cost.allowance s,fun p => u.piece p (j+1) (mem_Ico.mpr (by omega)) i⟩
  · exact Family.zero _ _

lemma assemble (p : P) (a : ℕ) (ha : a ∈ Ico 1 N) :
    unpack N (inputs N X₁) p a = X₁ p a := by
  rw [unpack,ite_eq_left ha]
  funext x;ext i
  change value x ((inputs N X₁ i).coeff (a-1) p) = _
  rw [mem_Ico] at ha
  rw [input_coeff,ite_eq_left (by omega),Nat.sub_add_cancel ha.1]
  exact component_apply ((u.controlled p).regular a (mem_Ico.mpr ha)) i x

lemma actuated (p : P) : active s (inputs N X₁) p = total (s.t p) N (X₁ p) := by
  have e := total_unpack s (inputs N X₁) p
  rw [input_short] at e
  exact e.symm.trans (Finset.sum_congr rfl fun a ha => congrArg
    (fun F : Torus.Field ι => (s.t p)^a • F) (u.assemble p a ha))

end Inputs
end HaefligerThurston.Prefix.Graded

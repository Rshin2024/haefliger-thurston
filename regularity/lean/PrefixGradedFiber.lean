import PrefixGradedResult
/-!
# The pointwise graded operations are independent of the input family

These formulas exhibit the actual formal BCH multiplication and the
coefficientwise inverse Taylor series evaluated on one input.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded
open Smooth Polynomial Finset Torus Hopf
open scoped Topology ContDiff
variable {P ι : Type} [Fintype ι] [DecidableEq ι]

abbrev realChart (ι : Type) [Fintype ι] [DecidableEq ι] := Evaluation.Poly.poly (Smooth.chart ι)
abbrev TimeField (ι : Type) [Fintype ι] := ι → (Fun ι)[X]

def model (N : ℕ) (J : Jet ι) : TimeField ι := fun i =>
  ∑ k ∈ range (N-1), C (component (J (k+1)) i) * X^k

def grades (N : ℕ) (U : TimeField ι) : Jet ι := fun a =>
  if a ∈ Ico 1 N then fun x =>
    WithLp.toLp 2 (fun i => value x ((U i).coeff (a-1))) else 0

def bch (n : ℕ) (J K : Jet ι) :=
  grades (n+2) (Evaluation.merge (realChart ι) X (Dynkin.polynomial (n+2))
    (model (n+2) J) (model (n+2) K))

def logAt (n : ℕ) (F : Torus.Field ι) :=
  grades (n+2) (Evaluation.log (realChart ι) X n (fun i => C (component F i)) (n+1))

def fiber (ι : Type) [Fintype ι] [DecidableEq ι] (p : P) :
    Evaluation.DiffMap (formal P ι) (realChart ι) :=
  Evaluation.Poly.extend ((Evaluation.Poly.embed (Smooth.chart ι)).comp (atIndex ι p))
    (Evaluation.Poly.flat _)

lemma fiber_C (p : P) (f : Coeff P ι) : (fiber ι p).hom (C f) = C (f p) :=
  Evaluation.Poly.extend_C _ _ _

lemma fiber_X (ι : Type) [Fintype ι] [DecidableEq ι] (p : P) :
    (fiber ι p).hom X = X := Evaluation.Poly.extend_X _ _

lemma fiber_coeff (p : P) (u : Poly P ι) (j : ℕ) : ((fiber ι p).hom u).coeff j = u.coeff j p := by
  induction u using Polynomial.induction_on' with
  | add f g h k => rw [map_add,coeff_add,h,k,coeff_add,Pi.add_apply]
  | monomial n c =>
    rw [←C_mul_X_pow_eq_monomial,map_mul,map_pow,fiber_C,fiber_X,
      coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split <;> rfl

lemma fiber_inputs (N : ℕ) (J : P → Jet ι) (p : P) :
    (fiber ι p).hom ∘ inputs N J = model N (J p) := by
  funext i
  simp only [Function.comp_apply,inputs,model,map_sum,map_mul,map_pow,fiber_C,fiber_X]

lemma fiber_tree (p : P) (U W : V P ι) (t : Term) :
    (fiber ι p).hom ∘ Evaluation.tree (formal P ι) X U W t =
      Evaluation.tree (realChart ι) X ((fiber ι p).hom ∘ U) ((fiber ι p).hom ∘ W) t := by
  induction t with
  | first | second => rfl
  | bracket a b ha hb =>
    rw [Evaluation.tree,Evaluation.tree,←ha,←hb,←(fiber ι p).bracket]
    funext i
    simp only [Function.comp_apply,Pi.smul_apply,smul_eq_mul,map_mul,fiber_X]

lemma fiber_merge (p : P) (U W : V P ι) (ts : Terms) :
    (fiber ι p).hom ∘ Evaluation.merge (formal P ι) X ts U W =
      Evaluation.merge (realChart ι) X ts ((fiber ι p).hom ∘ U) ((fiber ι p).hom ∘ W) := by
  have h : (fiber ι p).hom ∘ Evaluation.extra (formal P ι) X U W ts =
      Evaluation.extra (realChart ι) X ((fiber ι p).hom ∘ U) ((fiber ι p).hom ∘ W) ts := by
    induction ts with
    | nil => funext i;exact map_zero _
    | cons t ts ih =>
      obtain ⟨q,a,b⟩ := t
      rw [Evaluation.extra,Evaluation.extra,←ih,←fiber_tree]
      funext i
      simp only [Function.comp_apply,Pi.add_apply,Pi.smul_apply,map_add,(fiber ι p).smul]
  rw [Evaluation.merge,Evaluation.merge,←h]
  funext i
  simp only [Function.comp_apply,Pi.add_apply,map_add]

lemma unpack_fiber (N : ℕ) (U : V P ι) (p : P) :
    unpack N U p = grades N ((fiber ι p).hom ∘ U) := by
  funext a
  simp only [unpack,grades,Function.comp_apply,fiber_coeff];rfl

lemma unpack_bch (n : ℕ) (J K : P → Jet ι) (p : P) :
    unpack (n+2) (combine n (inputs (n+2) J) (inputs (n+2) K)) p = bch n (J p) (K p) := by
  rw [unpack_fiber,combine,fiber_merge,fiber_inputs,fiber_inputs];rfl

def constantInput (F : P → Torus.Field ι) : V P ι :=
  fun i => C (fun p => component (F p) i)

lemma unpack_log (n : ℕ) (F : P → Torus.Field ι) (p : P) :
    unpack (n+2) (inverseLog n (constantInput F)) p = logAt n (F p) := by
  have e : (fiber ι p).hom ∘ constantInput F = fun i => C (component (F p) i) :=
    funext fun _ => fiber_C _ _
  rw [unpack_fiber,inverseLog,(fiber ι p).log_map,fiber_X,e];rfl

end HaefligerThurston.Prefix.Graded

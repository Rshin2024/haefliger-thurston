import JetDerivation

/-! Differential ideals specify support on a coefficient algebra.
An extension to jet polynomials preserves support coefficientwise. -/
noncomputable section
namespace HaefligerThurston.Jets
open MvPolynomial HaefligerThurston.Sharp

variable {A ι : Type} [CommRing A] [Algebra ℚ A] [DecidableEq ι]
    {B : Chart ι A} {I K : Ideal A}

def Stable (B : Chart ι A) (I : Ideal A) := ∀ i f, f ∈ I → B.d i f ∈ I

structure Plateau (I K : Ideal A) where
  u : A
  outer : u ∈ K
  inner : ∀ f ∈ I, u*f = f

def lifted (I : Ideal A) (σ : Type) : Ideal (MvPolynomial σ A) := Ideal.map C I

lemma lift_stable (h : Stable B I) (J : Type) :
    Stable (chart B J) (lifted I (Variables ι J)) := by
  intro i f hf
  let K := lifted I (Variables ι J)
  change extend (B.d i) (shift i) f ∈ K
  induction hf using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨p,hp,rfl⟩ := e
    rw [extend_C]
    exact Ideal.mem_map_of_mem C (h i p hp)
  | zero => rw [map_zero];exact K.zero_mem
  | add _ _ _ _ h k => rw [map_add];exact K.add_mem h k
  | smul a p hp h =>
    rw [smul_eq_mul, Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact K.add_mem (K.mul_mem_left _ h) (K.mul_mem_right _ hp)

def Plateau.lift (p : Plateau I K) (σ : Type) : Plateau (lifted I σ) (lifted K σ) where
  u := C p.u
  outer := Ideal.mem_map_of_mem C p.outer
  inner := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem _ e =>
      obtain ⟨x,hx,rfl⟩ := e
      rw [←map_mul,p.inner _ hx]
    | zero => rw [mul_zero]
    | add _ _ _ _ h k => rw [mul_add,h,k]
    | smul a x _ h => rw [mul_smul_comm,h]

omit [Algebra ℚ A] in
lemma Plateau.sub (p : Plateau I K) : I ≤ K := by
  intro x hx
  simpa only [p.inner x hx] using K.mul_mem_right x p.outer

lemma Plateau.deriv (p : Plateau I K) (h : Stable B I) {x : A} (hx : x ∈ I) (i : ι) :
    x * B.d i p.u = 0 := by
  have e := congrArg (B.d i) (p.inner x hx)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,p.inner _ (h i _ hx)] at e
  exact add_left_cancel (by rw [e,add_zero] : B.d i x + x*B.d i p.u = B.d i x + 0)

def fields (ι : Type) (I : Ideal A) : Submodule ℚ (ι → A) where
  carrier := {X | ∀ i, X i ∈ I}
  zero_mem' := fun _ => I.zero_mem
  add_mem' := fun h k _ => I.add_mem (h _) (k _)
  smul_mem' := by
    intro q x h i
    change q • x i ∈ I
    rw [Algebra.smul_def]
    exact I.mul_mem_left _ (h i)

variable [Fintype ι]
theorem field_region (h : Stable B I) : Region B (fields ι I) where
  mixed := by
    intro P X hX j
    rw [vfBracket,act,act]
    exact I.sub_mem (I.sum_mem fun i _ => I.mul_mem_left _ (h _ _ (hX _)))
      (I.sum_mem fun i _ => I.mul_mem_right _ (hX _))
  axes := by
    intro X hX i j l
    unfold axis
    split
    · exact hX j
    · exact I.zero_mem
  coord := fun X hX i j => I.mul_mem_left (B.coord i) (hX j)


def Plateau.collar (p : Plateau I K) (h : Stable B I) (k : Stable B K) :
    Collar B (fields ι I) (fields ι K) where
  inner := field_region h
  outer := field_region k
  sub := fun _ hx j => p.sub (hx j)
  cut := {
    toFun := fun x => p.u • x
    map_add' := smul_add _
    map_smul' := fun q x => smul_comm p.u q x }
  support := fun X j => K.mul_mem_right (X j) p.outer
  id := by
    intro X hx; funext j
    exact p.inner _ (hx j)
  action := by
    intro P X hx
    change vfBracket B (p.u • P) X = vfBracket B P X
    funext j
    rw [vfBracket,vfBracket,act_mulfield,Pi.smul_apply,smul_eq_mul,act_mul]
    have a : act B X p.u = 0 := Finset.sum_eq_zero fun i _ => p.deriv h (hx i) i
    have h1 : act B P (X j) ∈ I := I.sum_mem fun i _ => I.mul_mem_left _ (h i _ (hx j))
    have h2 : act B X (P j) ∈ I := I.sum_mem fun i _ => I.mul_mem_right _ (hx i)
    rw [p.inner _ h1,a,p.inner _ h2]
    simp

end HaefligerThurston.Jets

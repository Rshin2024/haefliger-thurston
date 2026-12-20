import Evaluation
/-!
# Formal congruences in a coefficient algebra

The parameter may be a zero divisor. No cancellation, division or domain
hypothesis is used. In particular the lemmas apply to truncated parameters.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Jets MvPolynomial
variable {ι J A B : Type} [DecidableEq ι] [CommRing A] [CommRing B]
  [Algebra ℚ A] [Algebra ℚ B] {C₀ : Chart ι A} {D : Chart ι B}

def Cong {A : Type} [CommRing A] (z : A) (k : ℕ) (x y : A) := z^k ∣ x-y
def Flat (C : Chart ι A) (z : A) := ∀ i, C.d i z = 0
def Close {ι A : Type} [CommRing A] (z : A) (k : ℕ) (X Y : ι → A) :=
  ∀ i, Cong z k (X i) (Y i)

variable {z x y u v : A} {k m : ℕ}
namespace Cong
omit [Algebra ℚ A] in
@[refl] theorem refl (z : A) (k : ℕ) (x : A) : Cong z k x x := by simp [Cong]

omit [Algebra ℚ A] in
theorem zero (z x y : A) : Cong z 0 x y := by simp [Cong]

omit [Algebra ℚ A] in
theorem weaken (h : Cong z k x y) (e : m ≤ k) : Cong z m x y :=
  dvd_trans (pow_dvd_pow z e) h

omit [Algebra ℚ A] in
@[symm] theorem symm (h : Cong z k x y) : Cong z k y x := by
  unfold Cong at *
  rw [← neg_sub]
  exact dvd_neg.mpr h

omit [Algebra ℚ A] in
theorem trans (h : Cong z k x y) (e : Cong z k y u) : Cong z k x u := by
  unfold Cong at *
  simpa only [sub_add_sub_cancel] using dvd_add h e

omit [Algebra ℚ A] in
theorem add (h : Cong z k x y) (e : Cong z k u v) : Cong z k (x+u) (y+v) := by
  unfold Cong at *
  rw [show x+u-(y+v)=x-y+(u-v) by ring]
  exact dvd_add h e

omit [Algebra ℚ A] in
theorem sub (h : Cong z k x y) (e : Cong z k u v) : Cong z k (x-u) (y-v) := by
  unfold Cong at *
  rw [show x-u-(y-v)=x-y-(u-v) by ring]
  exact dvd_sub h e

omit [Algebra ℚ A] in
theorem mul (h : Cong z k x y) (e : Cong z k u v) : Cong z k (x*u) (y*v) := by
  unfold Cong at *
  rw [show x*u-y*v=(x-y)*u+y*(u-v) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right e _)

omit [Algebra ℚ A] in
theorem gain (h : Cong z k x y) : Cong z (k+1) (z*x) (z*y) := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, by rw [← mul_sub, hw, pow_succ']; ring⟩

omit [Algebra ℚ A] in
theorem sum {I : Type} {l : Finset I} {f g : I → A} (h : ∀ i ∈ l, Cong z k (f i) (g i)) :
    Cong z k (∑ i ∈ l, f i) (∑ i ∈ l, g i) := by
  unfold Cong; rw [← Finset.sum_sub_distrib]; exact Finset.dvd_sum h

theorem smul (h : Cong z k x y) (q : ℚ) : Cong z k (q • x) (q • y) := by
  simp only [Algebra.smul_def]
  exact (refl _ _ _).mul h

theorem deriv (h : Cong z k x y) (hz : Flat C₀ z) (i : ι) :
    Cong z k (C₀.d i x) (C₀.d i y) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨C₀.d i w, ?_⟩
  rw [← map_sub, hw, Derivation.leibniz, Derivation.leibniz_pow, hz]
  simp

theorem word (h : Cong z k x y) (hz : Flat C₀ z) (l : List ι) :
    Cong z k (partials C₀ l x) (partials C₀ l y) := by
  induction l with
  | nil => exact h
  | cons i l ih => exact ih.deriv hz i
end Cong

variable [Fintype ι]

theorem eval_close (φ : DiffMap C₀ D) {t : B} (ht : Flat D t) {X Y : J → B}
    (h : Close t k X Y) (p : MvPolynomial (Variables ι J) A) :
    Cong t k ((substitute φ X).hom p) ((substitute φ Y).hom p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [substitute_C, substitute_C]
  | add p q hp hq => rw [map_add, map_add]; exact hp.add hq
  | mul_X p j hp =>
    rw [map_mul, map_mul, substitute_X, substitute_X]
    exact hp.mul ((h j.1).word ht _)

def op (C : Chart ι A) (X : ι → A) (k : ℕ) (f : A) := (act C X)^[k] f

@[simp] lemma op_zero (C : Chart ι A) (X : ι → A) (f : A) : op C X 0 f = f := rfl

lemma op_succ (C : Chart ι A) (X : ι → A) (n : ℕ) (f : A) :
    op C X (n+1) f = act C X (op C X n f) := Function.iterate_succ_apply' _ _ _

lemma op_succ_right (C : Chart ι A) (X : ι → A) (n : ℕ) (f : A) :
    op C X (n+1) f = op C X n (act C X f) := Function.iterate_succ_apply _ _ _

theorem op_close {X Y : ι → A} (hz : Flat C₀ z) (h : Close z k X Y) (n : ℕ)
    (e : Cong z k u v) : Cong z k (op C₀ X n u) (op C₀ Y n v) := by
  induction n with
  | zero => exact e
  | succ n ih =>
    rw [op_succ, op_succ, act, act]
    exact Cong.sum fun i _ => (h i).mul (ih.deriv hz i)

theorem op_mem {I : Ideal A} {X : ι → A} (h : ∀ i, X i ∈ I)
    (n : ℕ) (f : A) : op C₀ X (n+1) f ∈ I := by
  rw [op_succ, act]
  exact I.sum_mem fun i _ => I.mul_mem_right _ (h i)

theorem DiffMap.op_map (φ : DiffMap C₀ D) (X : ι → A) (n : ℕ) (f : A) :
    φ.hom (op C₀ X n f) = op D (φ.hom ∘ X) n (φ.hom f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [op_succ, φ.action, ih, op_succ]

end HaefligerThurston.Evaluation

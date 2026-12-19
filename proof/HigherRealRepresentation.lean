import HigherRealLeft

/-!
# The diagonal pinned coefficient representation

Operators from distinct cells commute. Every right Weyl operation
commutes with the full representation. The Lie law is proved on the
whole polynomial coefficient ring, before restricting marker degrees.
-/

noncomputable section
namespace HaefligerThurston.Pinned.Ops
open Module MvPolynomial

variable {A R J : Type} [CommRing A] [Fintype R] [DecidableEq R]
    (τ : Option J → Aˣ)

def Central (c : Option J) (W : Ops R J A) : Prop :=
  (∀ a, Commute W (Y c a)) ∧ (∀ a, Commute W (U c a)) ∧
  ∀ a b, Commute W (marker c a b)

omit [Fintype R] in
lemma rightY_central (c : Option J) (d : J) (a : R) : Central c (rightY d a : Ops R J A) := by
  refine ⟨?_,?_,fun i j => (marker_rightY c d i j a).symm⟩
  · intro b;cases c <;> simp [Y,rightY_leftY]
  · intro b;cases c <;> simp [U,rightY_leftD]

omit [Fintype R] in
lemma rightD_central (c : Option J) (d : J) (a : R) : Central c (rightD d a : Ops R J A) := by
  refine ⟨?_,?_,fun i j => (marker_rightD c d i j a).symm⟩
  · intro b;cases c <;> simp [Y,rightD_leftY]
  · intro b;cases c <;> simp [U,rightD_leftD]

omit [Fintype R] in
lemma Y_central {c d : Option J} (h : c ≠ d) (a : R) : Central c (Y d a : Ops R J A) := by
  cases d with
  | none => simp [Central,Y]
  | some d =>
    refine ⟨?_,?_,fun i j => (marker_leftY c d i j a).symm⟩
    · intro b;cases c <;> simp [Y,leftYY]
    · intro b
      cases c with
      | none => simp [U]
      | some c =>
        have hn : c ≠ d := fun e => h (congrArg some e)
        exact (leftDY (by simp [u,hn])).symm

omit [Fintype R] in
lemma U_central {c d : Option J} (h : c ≠ d) (a : R) : Central c (U d a : Ops R J A) := by
  cases d with
  | none => simp [Central,U]
  | some d =>
    refine ⟨?_,?_,fun i j => (marker_leftD c d i j a).symm⟩
    · intro b
      cases c with
      | none => simp [Y]
      | some c =>
        have hn : d ≠ c := fun e => h (congrArg some e.symm)
        exact leftDY (by simp [u,hn])
    · intro b;cases c <;> simp [U,leftDD]

omit [Fintype R] in
lemma marker_central {c d : Option J} (h : c ≠ d) (a b : R) :
    Central c (marker d a b : Ops R J A) := by
  refine ⟨?_,?_,fun _ _ => marker_marker h.symm _ _ _ _⟩
  · intro t;cases c <;> simp [Y,marker_leftY]
  · intro t;cases c <;> simp [U,marker_leftD]

lemma central_cell {W : Ops R J A} {c : Option J} (h : Central c W)
    (f : K R (τ none : A)) : Commute W ((cell τ c).rho f) := by
  rw [Cell.rho_apply]
  apply Commute.sub_right
  · apply Commute.sum_right
    exact fun a _ => (commute_L τ h.1 _).mul_right (h.2.1 a)
  · apply Commute.sum_right
    intro a _
    apply Commute.sum_right
    exact fun b _ => (commute_L τ h.1 _).mul_right (h.2.2 a b)

lemma commute_cells {c d : Option J} (h : c ≠ d) (f g : K R (τ none : A)) :
    Commute ((cell τ c).rho f) ((cell τ d).rho g) := by
  apply central_cell
  exact ⟨fun a => (central_cell τ (Y_central h a) f).symm,
    fun a => (central_cell τ (U_central h a) f).symm,
    fun a b => (central_cell τ (marker_central h a b) f).symm⟩

variable [Fintype J]

def rho : K R (τ none : A) →ₗ[A] Ops R J A := ∑ c : Option J, (cell τ c).rho

theorem rho_lie (f g : K R (τ none : A)) :
    rho τ ⁅f,g⁆ = rho τ f * rho τ g - rho τ g * rho τ f := by
  simp only [rho,LinearMap.sum_apply]
  rw [Finset.sum_mul,Finset.mul_sum (a:=∑ c, (cell τ c).rho g),←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib,Finset.sum_eq_single c,Cell.rho_lie]
  · intro d _ hd
    exact sub_eq_zero.mpr (commute_cells τ hd.symm _ _).eq
  · simp

lemma rho_rightY (f : K R (τ none : A)) (c : J) (a : R) :
    Commute (rightY c a) (rho τ f) := by
  rw [rho,LinearMap.sum_apply]
  exact Commute.sum_right _ _ _ fun d _ => central_cell τ (rightY_central d c a) f

lemma rho_rightD (f : K R (τ none : A)) (c : J) (a : R) :
    Commute (rightD c a) (rho τ f) := by
  rw [rho,LinearMap.sum_apply]
  exact Commute.sum_right _ _ _ fun d _ => central_cell τ (rightD_central d c a) f

end HaefligerThurston.Pinned.Ops

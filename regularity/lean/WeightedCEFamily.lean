import WeightedCEWindowTorus

/-!
# A single choice of free lifts for every scale

The free ring, basis, row differential and lifted homotopy do not depend
on the scale. The specialization module and the semidirect-product Lie
bracket may vary. A fixed family of comparison maps is used, so the
finite-word estimates need only be supplied for these actual realizations.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section

variable {L : ℤ → Type} [∀ b, LieRing (L b)] [∀ b, LieAlgebra ℚ (L b)]
  {P B : ∀ b, Submodule ℚ (L b)} {n p : ℕ}

structure Scheme (S : ∀ b, Semidirect (P b) (B b)) (p n : ℕ) where
  R : Type
  A : Type
  ι : Type
  T : ℤ → Type
  [ring : Ring R]
  [addA : AddCommGroup A]
  [modA : Module R A]
  [ratA : Module ℚ A]
  [addT : ∀ b, AddCommGroup (T b)]
  [modT : ∀ b, Module Rᵐᵒᵖ (T b)]
  [ratT : ∀ b, Module ℚ (T b)]
  C : Row R A ι
  model : ∀ b, Realization (S b) C (T b) p
  cycles : C.Exact (n+1-p)

attribute [instance] Scheme.ring Scheme.addA Scheme.modA Scheme.ratA
  Scheme.addT Scheme.modT Scheme.ratT

namespace Scheme
variable {S : ∀ b, Semidirect (P b) (B b)} (Q : Scheme S p n)

def Lifts := {h : Q.A →ₗ[Q.R] Q.A // Q.C.Raises h ∧ Q.C.Contracts h (n+1-p)}

def chosen : Q.Lifts := Classical.indefiniteDescription _ (Q.C.free_lift _ Q.cycles)

def realize (h : Q.Lifts) (b : ℤ) : E (L b) →ₗ[ℚ] E (L b) :=
  (Q.model b).lower ∘ₗ Bal.extend (Q.T b) h.val ∘ₗ (Q.model b).lift

lemma realize_horizontal (h : Q.Lifts) (b : ℤ) : HorizontalAt (S b) p n (Q.realize h b) := by
  intro i hi z hz
  have m := (Q.model b).lift_mem i z hz
  have m' := Q.C.extend_raises h.property.1 m
  refine ⟨(Q.model b).lower_mem _ _ m',?_⟩
  simp only [realize,LinearMap.comp_apply,(Q.model b).lower_chain _ _ m',
    (Q.model b).lift_chain _ _ hz,← map_add,
    Q.C.extend_contracts h.property.2 (by omega : i < n+1-p) m,(Q.model b).retract _ _ hz]

end Scheme

variable {S : ∀ b, Semidirect (P b) (B b)}

structure Family (S : ∀ b, Semidirect (P b) (B b)) (n : ℕ) where
  rows : ∀ p, p < n → Scheme S (p+1) n

namespace Family
variable (R : Family S n)

def Choices := ∀ p (hp : p < n), (R.rows p hp).Lifts

def chosen : R.Choices := fun p hp => (R.rows p hp).chosen

def row (h : R.Choices) (b : ℤ) (p : ℕ) : E (L b) →ₗ[ℚ] E (L b) :=
  if hp : p < n then (R.rows p hp).realize (h p hp) b else 0

def horizontal (h : R.Choices) (b : ℤ) := (S b).assemble n (R.row h b)

def total (h : R.Choices) (b : ℤ) := series (R.horizontal h b) n

lemma horizontal_id (h : R.Choices) (b : ℤ) : Horizontal (S b) n (R.horizontal h b) := by
  intro p i hi z hz
  have hp : p < n := by omega
  have e : HorizontalAt (S b) (p+1) n (R.row h b p) := by
    rw [row,dite_eq_left hp]
    exact (R.rows p hp).realize_horizontal (h p hp) b
  obtain ⟨hm,he⟩ := e i hi z hz
  unfold horizontal
  rw [(S b).assemble_bi _ hp hz]
  refine ⟨hm,?_⟩
  cases i with
  | zero =>
    rw [bi_zero] at hz
    rw [(S b).hor_B hz,map_zero] at he ⊢
    exact he
  | succ i =>
    rw [(S b).assemble_bi _ hp ((S b).hor_mem hz)]
    exact he

theorem total_id (h : R.Choices) (b : ℤ) (hp : p < n) {z : E (L b)}
    (hz : z ∈ W (B b) (p+1)) :
    d (R.total h b z) + R.total h b (d z) = z ∧ R.total h b z ∈ marked (B b) (p+1) := by
  have H := R.horizontal_id h b
  have a : z ∈ bi (P b) (B b) 0 (p+1) := by rwa [bi_zero]
  refine ⟨H.series_identity (by omega) hp a,?_⟩
  unfold total
  simpa only [Nat.zero_add] using H.series_support n (by omega) a

end Family
end
end HaefligerThurston.WeightedCE

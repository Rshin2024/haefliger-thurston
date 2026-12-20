import FiniteCritical.ComponentLift
import FiniteDirect.Order

/-!
# A local additive test kills a whole neighborhood

The small-small word from the fixed-first theorem is used at a common
radius. Every signed suffix fits the test. There is no extension of a
discontinuous homomorphism through a limiting operation.
-/

noncomputable section
namespace FiniteTransport.JointOne

open Equiv Metric Critical Critical.Word
open scoped commutatorElement

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M : Type*} [AddCommGroup M] {r : ℕ}

/-- Additivity on a fixed small neighborhood, for every supporting radius.
The second vertex and the product are enough to make an affine triangle. -/
def LocalAdd (r : ℕ) (f : Perm V → M) : Prop :=
  ∀ R : ℝ, ∀ g h : Perm V, Small r R (1/4) h → Small r R (1/4) (g*h) →
    f (g*h) = f g + f h

variable {f : Perm V → M}

theorem LocalAdd.one (h : LocalAdd r f) : f 1 = 0 := by
  have h₁ := (Small.one (E:=V) r 1).mono le_rfl (by norm_num : (0:ℝ) ≤ 1/4)
  have e := h 1 1 1 h₁ (by rwa [one_mul])
  rw [one_mul] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

theorem LocalAdd.inv {R : ℝ} (h : LocalAdd r f) (g : Perm V)
    (hg : Small r R (1/4) g) : f g⁻¹ = - f g := by
  have h₁ := (Small.one (E:=V) r R).mono le_rfl (by norm_num : (0:ℝ) ≤ 1/4)
  have e := h R g⁻¹ g hg (by rwa [inv_mul_cancel])
  rw [inv_mul_cancel,h.one] at e
  exact eq_neg_of_add_eq_zero_left e.symm

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
theorem short_eval (ps : List (Perm V × Perm V)) (P : Perm V → Prop)
    (h : ∀ p ∈ ps, P p.1 ∧ P p.2) : Short P (4*ps.length) (eval ps) := by
  induction ps with
  | nil => exact Short.one _ _
  | cons p ps ih =>
    rw [List.forall_mem_cons] at h
    rw [eval_cons,List.length_cons]
    exact ((Component.short_comm h.1.1 h.1.2).mul (ih h.2)).weaken (by omega)

theorem LocalAdd.eval_zero (h : LocalAdd r f) (ps : List (Perm V × Perm V))
    (P : Perm V → Prop) (hp : ∀ p ∈ ps, P p.1 ∧ P p.2) {R : ℝ}
    (budget : ∀ g, Short P (4*ps.length) g → Small r R (1/4) g) :
    f (eval ps) = 0 := by
  induction ps with
  | nil => exact h.one
  | cons p ps ih =>
    rw [List.forall_mem_cons] at hp
    rw [List.length_cons] at budget
    have a := Short.of hp.1.1
    have b := Short.of hp.1.2
    have t := short_eval ps P hp.2
    have v := b.inv.mul t
    have u := a.inv.mul v
    have w := b.mul u
    have small {i : ℕ} {z : Perm V} (k : Short P i z) (e : i ≤ 4*(ps.length+1)) :=
      budget z (k.weaken e)
    have hz := ih hp.2 (fun _ h => small h (by omega))
    rw [eval_cons,commutatorElement_def]
    simp only [mul_assoc]
    rw [h R _ _ (small w (by omega)) (small (a.mul w) (by omega)),
      h R _ _ (small u (by omega)) (small w (by omega)),
      h R _ _ (small v (by omega)) (small u (by omega)),
      h R _ _ (small t (by omega)) (small v (by omega)),
      h.inv _ (small a (by omega)),h.inv _ (small b (by omega)),hz]
    abel

theorem LocalAdd.kill {R a : ℝ} {m : ℕ} (h : LocalAdd r f)
    (ha : 0 ≤ a) (hcost : (((4*m : ℕ) : ℝ)+1)*letterCost r*a ≤ 1/4)
    {z : Perm V} (hw : Both r R a m z) : f z = 0 := by
  obtain ⟨ps,hl,hp,rfl⟩ := hw
  apply h.eval_zero ps _ hp (R:=R)
  intro x hx
  rw [hl] at hx
  exact (small_short ha (hcost.trans (by norm_num)) hx).mono le_rfl hcost

variable [FiniteDimensional ℝ V] [Nontrivial V]

/-- Move any prescribed support to the unit ball and transfer the whole
finite product back, controlling every entry before applying the test. -/
theorem LocalAdd.threshold (h : LocalAdd r f) (gen : FixedLocal V r) (R : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : Perm V, Small r R ε g → f g = 0 := by
  obtain ⟨p,hp,_,_,hm⟩ := Calculus.relativeCompression V R
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1)
  let S := max R 1 + 1
  have hs : 2 ≤ S := by unfold S; linarith [le_max_right R (1:ℝ)]
  have hg : Actor S (p 1) :=
    ⟨fun x hx => hp.outside _ _ (by simpa [Metric.mem_closedBall] using hx),hp.regular _,hp.back _⟩
  obtain ⟨B,hB,down⟩ := Calculus.small_image r hg (hm.mono_right Metric.ball_subset_closedBall)
  obtain ⟨D,hD,up⟩ := hg.inv.conj_bound r
  obtain ⟨m,c,C,hc,hC,decomp⟩ := Word.corollary_small gen (by norm_num : (1:ℝ) < 2)
  have hb := zero_lt_one.trans_le hB
  have hd := zero_lt_one.trans_le hD
  let L := (((4*m : ℕ) : ℝ)+1)*letterCost r
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le (by simp) (letter_one r)
  have lp := zero_lt_one.trans_le hL
  let d := min c (min 1 (((1/4)/(L*D*C))^2))
  have hδ : 0 < d := by unfold d; positivity
  have d₁ : d ≤ c := min_le_left _ _
  have d₂ : d ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have d₃ : d ≤ ((1/4)/(L*D*C))^2 := (min_le_right _ _).trans (min_le_right _ _)
  have cost : L*(D*(C*√d)) ≤ 1/4 := by
    rw [← mul_assoc,← mul_assoc]
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < L*D*C)).mp
      (Real.sqrt_le_iff.mpr ⟨by positivity,d₃⟩)
  have e : C*√d ≤ 1 := by
    have h' : C*√d ≤ D*(C*√d) := le_mul_of_one_le_left (by positivity) hD
    exact h'.trans ((le_mul_of_one_le_left (by positivity) hL).trans
      (cost.trans (by norm_num)))
  refine ⟨d/B,div_pos hδ hb,?_⟩
  intro g hg'
  have hsmall := down (d/B) ((div_le_one hb).mpr (d₂.trans hB)) g hg'
  rw [mul_div_cancel₀ _ hb.ne'] at hsmall
  obtain ⟨ps,hlen,hps,he⟩ := decomp d hδ.le d₁ _ hsmall
  apply h.kill (R:=S) (m:=m) (by positivity : 0 ≤ D*(C*√d)) cost
  refine ⟨ps.map fun q => ((p 1)⁻¹*q.1*((p 1)⁻¹)⁻¹,(p 1)⁻¹*q.2*((p 1)⁻¹)⁻¹),?_,?_,?_⟩
  · rwa [List.length_map]
  · intro q hq
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hq
    exact ⟨up _ e _ ((hps u hu).1.mono hs le_rfl), up _ e _ ((hps u hu).2.mono hs le_rfl)⟩
  · rw [eval_conj,he]
    simp [mul_assoc]

end FiniteTransport.JointOne

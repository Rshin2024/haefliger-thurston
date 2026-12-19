import FactorRealSobolev
import RapidLinear
import RapidSplitting

/-!
# Factorization on every ball in every finite-dimensional real normed space

A scaled linear equivalence carries the chosen ball into the closed
Euclidean unit ball. The same word length works at all radii.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open HaefligerThurston.Rapid HaefligerThurston.Summation
open Set Metric

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {b J : ℕ}

lemma shrink_linear [FiniteDimensional ℝ F] (e : E ≃L[ℝ] F) (b : ℕ) :
    ∃ a : E ≃L[ℝ] F, MapsTo a (closedBall 0 (b:ℝ)) (closedBall 0 1) := by
  let r := ‖e.toContinuousLinearMap‖ * b
  have hr : 0 ≤ r := mul_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  let t := (r+1)⁻¹
  have ht : 0 < t := by unfold t; positivity
  let d : F ≃ₗ[ℝ] F := LinearEquiv.smulOfUnit (Units.mk0 t ht.ne')
  refine ⟨e.trans d.toContinuousLinearEquiv,?_⟩
  intro x hx
  have he : ‖e x‖ ≤ r := mem_closedBall_zero_iff.mp (linear_region e b hx)
  rw [mem_closedBall_zero_iff]
  change ‖t • e x‖ ≤ 1
  rw [norm_smul,Real.norm_of_nonneg ht.le]
  exact (mul_le_mul_of_nonneg_left (he.trans (le_add_of_nonneg_right zero_le_one)) ht.le).trans_eq
    (inv_mul_cancel₀ (by positivity))

section Transport
variable [ProperSpace E] [ProperSpace F]

lemma linear_major (e : E ≃L[ℝ] F) (g : Diff E) (n : ℕ) :
    gauge (linearChange e g) n ≤ (linearCost e n+1) * gauge g n :=
  (linear_gauge e g n).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (gauge_nn _ _))

def transport_estimate (e : E ≃L[ℝ] F)
    (he : MapsTo e (closedBall 0 (b:ℝ)) (closedBall 0 1))
    (P : Rapid.Estimate F 1 J) : Rapid.Estimate E b J := by
  let A := fun n => linearCost e n + 1
  let B := fun n => linearCost e.symm n + 1
  have ha (n : ℕ) : 1 ≤ A n := le_add_of_nonneg_left (linearCost_nn _ _)
  have hb (n : ℕ) : 1 ≤ B n := le_add_of_nonneg_left (linearCost_nn _ _)
  have hap (n) := zero_lt_one.trans_le (ha n)
  have hbp (n) := zero_lt_one.trans_le (hb n)
  refine ⟨P.s,‖e.symm.toContinuousLinearMap‖ * P.outer,P.c / A P.s,P.star,P.index,P.cut,
    fun n => B n * P.C n * A (P.index n),?_,?_⟩
  · exact ⟨div_pos P.positive.1 (hap _),P.positive.2.1,
      fun n => ⟨(P.positive.2.2 n).1,mul_pos
        (mul_pos (hbp n) (P.positive.2.2 n).2) (hap _)⟩⟩
  intro g hg δ hd hd' hs
  have h₀ : gauge (linearChange e g) P.s ≤ P.c * δ^17 := by
    apply (linear_major e g P.s).trans
    apply (mul_le_mul_of_nonneg_left hs (hap _).le).trans
    change A P.s * (P.c/A P.s*δ^17) ≤ _
    exact le_of_eq (by have := hap P.s; field_simp)
  have h₁ : Inside (linearChange e g).val ((1:ℕ):ℝ) := by
    rw [Nat.cast_one]
    exact linear_inside e g hg he
  obtain ⟨w,hw,heq,hcost⟩ := P.factor _ h₁ δ hd hd' h₀
  refine ⟨onWord (linearChange e.symm).toMonoidHom w,by rw [length_onWord]; exact hw,?_,?_⟩
  · rw [val_map,heq]
    exact linear_cancel e g
  · intro t ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    obtain ⟨hL,hR,h⟩ := hcost v hv
    refine ⟨linear_inside e.symm _ hL (linear_region e.symm P.outer),
      linear_inside e.symm _ hR (linear_region e.symm P.outer),?_⟩
    intro n hn
    obtain ⟨hl,hr⟩ := h n hn
    have hc := (P.positive.2.2 n).2.le
    constructor
    · apply (linear_major e.symm v.1 n).trans
      apply (mul_le_mul_of_nonneg_left hl (hbp _).le).trans
      change B n * (P.C n * δ) ≤ B n * P.C n * A (P.index n) * δ
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (mul_nonneg (hbp n).le hc) (ha _)) hd.le
    · apply (linear_major e.symm v.2 n).trans
      apply (mul_le_mul_of_nonneg_left hr (hbp _).le).trans
      have hx : gauge (linearChange e g) (P.index n) ≤ A (P.index n)*gauge g (P.index n) :=
        linear_major e g _
      apply (mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hc)
          (by positivity : 0 ≤ δ^8)) (hbp n).le).trans
      exact le_of_eq (by ring)

end Transport

variable (E) [FiniteDimensional ℝ E]

theorem factors : Rapid.Factors E := by
  rcases subsingleton_or_nontrivial E with h|h
  · refine ⟨0,fun b => ⟨⟨0,0,1,1,id,fun _ => 1,fun _ => 1,?_,?_⟩⟩⟩
    · exact ⟨zero_lt_one,zero_lt_one,fun _ => ⟨zero_lt_one,zero_lt_one⟩⟩
    intro g _ _ _ _ _
    refine ⟨[],le_rfl,?_,by simp⟩
    apply Subtype.ext
    apply Equiv.ext
    intro x
    exact h.elim _ _
  · let n := Module.finrank ℝ E
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Module.finrank_pos (R:=ℝ) (M:=E))
    let F := EuclideanSpace ℝ (Fin n)
    let e : E ≃L[ℝ] F := ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_euclideanSpace,Fintype.card_fin])
    obtain ⟨J,⟨P⟩⟩ := euclidean_estimate (Fin n)
    refine ⟨J,fun b => ?_⟩
    obtain ⟨a,ha⟩ := shrink_linear e b
    exact ⟨transport_estimate a ha P⟩

theorem splitting : Nonempty (Rapid.scale E).Splitting := (factors E).splitting

end HaefligerThurston.Factor.Concrete

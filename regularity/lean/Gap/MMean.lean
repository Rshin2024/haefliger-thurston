import Gap.MOpDefs

/-!
# The two-letter operator as a positive self-adjoint contraction

The averaged pullbacks use both ordered pairs. Reversal of multiplication
in pullback puts the inverse on the first letter in the matrix word.
-/
noncomputable section
namespace Gap
open MeasureTheory Filter
open scoped InnerProductSpace

variable {I : Type} [Fintype I] {M : I → Mat ℤ} {p : ℕ} {δ : ℝ}

theorem Q_apply_rep_ae (h : Letters p M δ) (o : I) (x : H)
    (f : ℝ → ℝ) (hf : ⇑x =ᵐ[volume] f) :
    ∀ᵐ y ∂volume, Q p M o x y =
      avg (fun i : I => |(actor p M o i).den y|⁻¹ * f ((actor p M o i).mob y)) :=
  meanOp_apply_rep_ae (fun i : I => V (actor p M o i)) x
    (fun i y => |(actor p M o i).den y|⁻¹ * f ((actor p M o i).mob y))
    (fun i => V_apply_rep_ae (actor_det h o i) x f hf)

theorem Q_contraction (h : Letters p M δ) (o : I) (x : H) :
    ‖Q p M o x‖ ≤ ‖x‖ :=
  meanOp_contraction (fun i : I => V (actor p M o i))
    (fun i y => (V_norm (actor_det h o i) y).le) x

theorem P_apply_rep_ae (h : Letters p M δ) (x : H)
    (f : ℝ → ℝ) (hf : ⇑x =ᵐ[volume] f) :
    ∀ᵐ y ∂volume, P p M x y =
      avg (fun i : I × I => |(actor p M i.1 i.2).den y|⁻¹ * f ((actor p M i.1 i.2).mob y)) :=
  meanOp_apply_rep_ae (fun i : I × I => V (actor p M i.1 i.2)) x
    (fun i y => |(actor p M i.1 i.2).den y|⁻¹ * f ((actor p M i.1 i.2).mob y))
    (fun i => V_apply_rep_ae (actor_det h i.1 i.2) x f hf)

theorem P_contraction (h : Letters p M δ) (x : H) :
    ‖P p M x‖ ≤ ‖x‖ :=
  meanOp_contraction (fun i : I × I => V (actor p M i.1 i.2))
    (fun i y => (V_norm (actor_det h i.1 i.2) y).le) x

theorem P_symm (h : Letters p M δ) (x y : H) :
    ⟪P p M x,y⟫_ℝ = ⟪x,P p M y⟫_ℝ := by
  rw [P, inner_meanOp_left, inner_meanOp_right, avg, avg]
  apply congrArg (fun s : ℝ => s / (Fintype.card (I × I) : ℝ))
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.prodComm I I)
    (fun i : I × I => ⟪x,V (actor p M i.1 i.2) y⟫_ℝ))
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [V_adjoint (actor_det h i.1 i.2), actor_adj]
  rfl

private def reverseQ (p : ℕ) (M : I → Mat ℤ) (o : I) : Op :=
  meanOp fun i => V (actor p M o i).adj

private theorem reverse_mul (h : Letters p M δ) (o : I) :
    reverseQ p M o * Q p M o = P p M := by
  rw [reverseQ,Q,meanOp_mul,P]
  apply congrArg meanOp
  funext i
  have h₁ : (actor p M o i.1).adj.det = 1 := by rw [Mat.det_adj,actor_det h]
  rw [← V_mul (actor_det h o i.2) h₁,actor_mul h]

theorem P_form (h : Letters p M δ) (o : I) (x y : H) :
    ⟪P p M x,y⟫_ℝ = ⟪Q p M o x,Q p M o y⟫_ℝ := by
  rw [← reverse_mul h o]
  change ⟪reverseQ p M o (Q p M o x),y⟫_ℝ = _
  rw [reverseQ, inner_meanOp_left, Q, inner_meanOp_right]
  apply congrArg avg
  funext i
  have h₁ : (actor p M o i).adj.det = 1 := by rw [Mat.det_adj,actor_det h]
  rw [V_adjoint h₁, Mat.adj_adj]

theorem Q_square (h : Letters p M δ) (o : I) (x : H) :
    ‖Q p M o x‖^2 = ⟪P p M x,x⟫_ℝ := by
  rw [P_form h o,real_inner_self_eq_norm_sq]

end Gap

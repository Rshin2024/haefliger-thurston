import PrefixGradedCost
/-!
# One homogeneous trigonometric coefficient

The degree and both frequency radii are tracked during each operation.
All translation symmetries can be specified simultaneously.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded
open MeasureTheory Smooth Phase Torus Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {P ι : Type} [Fintype ι] [DecidableEq ι] {N a b : ℕ} {s : Parameters P ι N}
    {A B : ℝ} {f g : Fun ι} {p : P}

def Fixed (S : Set (Space ι)) (f : Fun ι) := ∀ v ∈ S, ∀ x, f.val (v+x) = f.val x

structure Piece (s : Parameters P ι N) (p : P) (a : ℕ) (A : ℝ) (f : Fun ι) : Prop where
  per : Per f
  fixed : Fixed (s.sym p) f
  cut : Witness.Cut (s.t p) (s.H p) (s.h p) A N a (hat f)

namespace Piece
variable (u : Piece s p a A f)

omit [DecidableEq ι] in
lemma zero (s : Parameters P ι N) (p : P) (a : ℕ) : Piece s p a 0 0 := by
  refine ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun k => ?_,fun k _ => ?_,fun k _ => hat_zero k⟩
  · rw [hat_zero,norm_zero]
  · rw [hat_zero,norm_zero,mul_zero]

include u

omit [DecidableEq ι] in
lemma nn : 0 ≤ A := (norm_nonneg _).trans (u.cut.1 0)

omit [DecidableEq ι] in
lemma enlarge (e : A ≤ B) : Piece s p a B f :=
  ⟨u.per,u.fixed,Witness.Cut.enlarge (s.pos p).le e u.cut⟩

omit [DecidableEq ι] in
lemma add (v : Piece s p a B g) : Piece s p a (A+B) (f+g) := by
  refine ⟨fun q x => congrArg₂ (· + ·) (u.per q x) (v.per q x),
    fun q h x => congrArg₂ (· + ·) (u.fixed q h x) (v.fixed q h x),?_⟩
  refine ⟨fun k => ?_,fun k hk => ?_,fun k hk => ?_⟩
  · rw [hat_add]
    exact (norm_add_le _ _).trans (add_le_add (u.cut.1 k) (v.cut.1 k))
  · rw [hat_add,mul_add]
    exact (norm_add_le _ _).trans (add_le_add (u.cut.2.1 k hk) (v.cut.2.1 k hk))
  · rw [hat_add,u.cut.2.2 k hk,v.cut.2.2 k hk,zero_add]

omit [DecidableEq ι] in
lemma sub (v : Piece s p a B g) : Piece s p a (A+B) (f-g) := by
  refine ⟨fun q x => congrArg₂ (· - ·) (u.per q x) (v.per q x),
    fun q h x => congrArg₂ (· - ·) (u.fixed q h x) (v.fixed q h x),?_⟩
  refine ⟨fun k => ?_,fun k hk => ?_,fun k hk => ?_⟩
  · rw [hat_sub]
    exact (norm_sub_le _ _).trans (add_le_add (u.cut.1 k) (v.cut.1 k))
  · rw [hat_sub,mul_add]
    exact (norm_sub_le _ _).trans (add_le_add (u.cut.2.1 k hk) (v.cut.2.1 k hk))
  · rw [hat_sub,u.cut.2.2 k hk,v.cut.2.2 k hk,sub_self]

omit [DecidableEq ι] in
lemma rat (q : ℚ) : Piece s p a (‖(q:ℂ)‖*A) (q • f) := by
  refine ⟨fun y x => congrArg (fun b : ℝ => q • b) (u.per y x),
    fun y h x => congrArg (fun b : ℝ => q • b) (u.fixed y h x),?_⟩
  refine ⟨fun k => ?_,fun k hk => ?_,fun k hk => ?_⟩
  · rw [hat_rat,norm_mul];exact mul_le_mul_of_nonneg_left (u.cut.1 k) (norm_nonneg _)
  · rw [hat_rat,norm_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (u.cut.2.1 k hk) (norm_nonneg _)
  · rw [hat_rat,u.cut.2.2 k hk,mul_zero]

lemma fixed_dir (i : ι) : Fixed (s.sym p) ((Smooth.chart ι).d i f) := by
  intro v hv x
  have ha : HasFDerivAt (fun y => v+y) (ContinuousLinearMap.id ℝ (Space ι)) x :=
    (hasFDerivAt_id x).const_add _
  have he := (Smooth.diff f (v+x)).hasFDerivAt.comp (f:=fun y => v+y) x ha
  rw [ContinuousLinearMap.comp_id,show f.val ∘ (fun y => v+y) = f.val from
    funext (u.fixed v hv)] at he
  rw [Smooth.deriv_apply,Smooth.deriv_apply,he.fderiv]

lemma deriv (i : ι) : Piece s p a (slope ι (a*s.H p)*A) ((Smooth.chart ι).d i f) := by
  have he (k : ι → ℤ) :
      ‖hat ((Smooth.chart ι).d i f) k‖ ≤ slope ι (a*s.H p) * ‖hat f k‖ := by
    rw [hat_dir u.per,norm_mul]
    by_cases hk : a*s.H p < ‖k‖
    · rw [u.cut.2.2 k hk,norm_zero,mul_zero,mul_zero]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply ((differential (freq k)).le_opNorm (unit i)).trans
    rw [Evaluation.unit_norm,mul_one]
    exact (differential_norm _).trans
      (mul_le_mul_of_nonneg_left (freq_le (le_of_not_gt hk)) (by positivity))
  have hs : 0 ≤ slope ι (a*s.H p) := by have := s.posH p;unfold Torus.slope;positivity
  refine ⟨Periodic.dir u.per (Smooth.smooth f) (unit i),u.fixed_dir i,
    fun k => (he k).trans (mul_le_mul_of_nonneg_left (u.cut.1 k) hs),fun k hk => ?_,fun k hk => ?_⟩
  · rw [mul_left_comm]
    exact (he k).trans (mul_le_mul_of_nonneg_left (u.cut.2.1 k hk) hs)
  · rw [hat_dir u.per,u.cut.2.2 k hk,mul_zero]

omit u in
lemma cost : (box ι (a*s.H p)).card ≤ count ι (a*s.H p) :=
  cardinal ι (by have := s.posH p;positivity)

lemma sup (x : Space ι) : |value x f| ≤ count ι (a*s.H p)*A := by
  have ha : 0 ≤ a*s.H p := mul_nonneg (Nat.cast_nonneg _) (s.posH p).le
  have hx : |value x f| = ‖lift f x‖ := by rw [lift,Complex.norm_real,Real.norm_eq_abs]
  rw [hx,expansion ha u.per u.cut.2.2,Blend.polyChar]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_card_nsmul _ _ A (fun k _ => by
    rw [norm_mul,char_norm,mul_one];exact u.cut.1 k)).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (cost (s:=s) (p:=p) (a:=a)) u.nn

end Piece
end HaefligerThurston.Prefix.Graded

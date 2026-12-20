import Range.RDelta

/-! Correct evaluations in increasing parameter degree. No acyclicity above the
target range is used in the differential equation. -/
noncomputable section
namespace HTRange.R
open FiniteOrderTools.Placement.Linear

namespace Carrier

private theorem grade_down {D : Model} {m : ℕ} {x : D.A} (hx : x ∈ D.grade m) :
    D.d x ∈ D.grade (m - 1) := by
  cases m with
  | zero =>
    rw [Model.grade_zero, AddSubgroup.mem_bot] at hx
    rw [hx, map_zero]
    exact AddSubgroup.zero_mem _
  | succ m => exact Model.d_grade hx

private theorem diff_cancel {D L : Model} (R H A : D.A →+ L.A) (s : ℤ)
    (h : ∀ x, A x = R x - L.d (H x) - s • H (D.d x)) (x : D.A) :
    L.d (A x) - s • A (D.d x) = L.d (R x) - s • R (D.d x) := by
  rw [h, h, map_sub, map_sub, L.d_sq, D.d_sq, map_zero, smul_zero, sub_zero, sub_zero,
    map_zsmul, smul_sub]
  abel

private theorem diff_zero {D L : Model} {B : Type} {Q : Cuts L B} {p n : ℕ}
    (T : Contract Q p) (R : D.A →+ L.A) (s : ℤ) {x : D.A}
    (h : R x ∈ L.grade n) (hm : Q.Mixed (R x)) (hn : n ≤ p)
    (hd : L.d (R x) - s • R (D.d x) = 0) :
    R x - L.d (T.T (R x)) - s • T.T (R (D.d x)) = 0 := by
  have he := T.mixedEq hn h hm
  rw [sub_eq_zero.mp hd, map_zsmul] at he
  exact sub_eq_zero.mpr (sub_eq_iff_eq_add'.mpr he.symm)

variable {W : ℕ → Type} {p k m : ℕ} (C : Carrier W p)

structure Eval (E : ∀ k, C.Ops k) : Prop where
  grade : ∀ {k m} (w : W k) {x}, x ∈ (C.D w).grade m →
    E k w x ∈ (C.L w).grade (m+k)
  mask : ∀ {k m} (w : W k) (S : Set (C.A w)) {x}, x ∈ (C.D w).grade m →
    ((C.Q w).keep S).linear (E k w x) = E k w (((C.P w).keep S).linear x)
  eq : ∀ {k m} (w : W k) {x}, x ∈ (C.D w).grade m →
    (C.L w).d (E k w x) = C.bound E k w x + (-1 : ℤ)^k • E k w ((C.D w).d x)

structure Corrected (E A : ∀ k, C.Ops k) : Prop extends C.Eval A where
  mixed : ∀ {k m} (w : W k) {x}, m+k ≤ p → x ∈ (C.D w).grade m →
    (C.P w).Mixed x → A k w x = 0
  single : ∀ {m} (w : W 0) (a : C.A w) {x}, x ∈ (C.D w).grade m →
    ((C.P w).keep {a}).linear x = x → A 0 w x = E 0 w x

/-- The residual before correcting in the current degree. -/
private def residual (E : ∀ k, C.Ops k) : ∀ k, C.Ops k
  | 0 => E 0
  | k+1 => E (k+1) - C.delta (fun v => (C.contract v).T.comp (residual E k v))

private def homotopy (E : ∀ k, C.Ops k) (k : ℕ) : C.Ops k :=
  fun w => (C.contract w).T.comp (C.residual E k w)

private def answer (E : ∀ k, C.Ops k) (k : ℕ) : C.Ops k :=
  C.residual E k - (fun w => (C.L w).d.comp (C.homotopy E k w)) -
    (-1 : ℤ)^k • (fun w => (C.homotopy E k w).comp (C.D w).d)

variable {E : ∀ k, C.Ops k}

private theorem residual_eq (E : ∀ k, C.Ops k) :
    C.residual E = E - C.bound (C.homotopy E) := by
  funext l
  cases l with
  | zero => rw [Pi.sub_apply, bound_zero, sub_zero, residual]
  | succ l => rw [Pi.sub_apply, bound_succ, residual]; rfl

private theorem answer_apply (E : ∀ k, C.Ops k) (w : W k) (x : (C.D w).A) :
    C.answer E k w x = C.residual E k w x - (C.L w).d (C.homotopy E k w x)
      - (-1 : ℤ)^k • C.homotopy E k w ((C.D w).d x) := by
  simp only [answer, Pi.sub_apply, Pi.smul_apply, AddMonoidHom.sub_apply,
    AddMonoidHom.smul_apply, AddMonoidHom.comp_apply]

private theorem residual_grade (h : C.Eval E) (w : W k) {x} (hx : x ∈ (C.D w).grade m) :
    C.residual E k w x ∈ (C.L w).grade (m+k) := by
  induction k with
  | zero => exact h.grade w hx
  | succ k ih =>
    rw [residual, Pi.sub_apply, AddMonoidHom.sub_apply]
    refine AddSubgroup.sub_mem _ (h.grade w hx) (C.delta_grade ?_ w hx)
    intro v z hz
    exact (C.contract v).grade (ih v hz)

private theorem homotopy_grade (h : C.Eval E) (w : W k) {x} (hx : x ∈ (C.D w).grade m) :
    C.homotopy E k w x ∈ (C.L w).grade (m+k+1) :=
  (C.contract w).grade (C.residual_grade h w hx)

private theorem residual_mask (h : C.Eval E) (w : W k) (S : Set (C.A w)) {x}
    (hx : x ∈ (C.D w).grade m) :
    ((C.Q w).keep S).linear (C.residual E k w x) =
      C.residual E k w (((C.P w).keep S).linear x) := by
  induction k with
  | zero => exact h.mask w S hx
  | succ k ih =>
    change ((C.Q w).keep S).linear ((E (k+1) - C.delta (C.homotopy E k)) w x) =
      (E (k+1) - C.delta (C.homotopy E k)) w (((C.P w).keep S).linear x)
    simp only [Pi.sub_apply, AddMonoidHom.sub_apply, map_sub, h.mask w S hx]
    congr 1
    refine C.delta_mask (m := m) (n := m+k+1) (fun v _ hz => C.homotopy_grade h v hz)
      ?_ w S hx
    intro v T z hz
    rw [homotopy, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      (C.contract v).commute T (C.residual_grade h v hz), ih v T hz]

private theorem homotopy_mask (h : C.Eval E) (w : W k) (S : Set (C.A w)) {x}
    (hx : x ∈ (C.D w).grade m) :
    ((C.Q w).keep S).linear (C.homotopy E k w x) =
      C.homotopy E k w (((C.P w).keep S).linear x) := by
  rw [homotopy, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    (C.contract w).commute S (C.residual_grade h w hx), C.residual_mask h w S hx]

private theorem answer_grade (h : C.Eval E) (w : W k) {x} (hx : x ∈ (C.D w).grade m) :
    C.answer E k w x ∈ (C.L w).grade (m+k) := by
  rw [answer_apply]
  refine AddSubgroup.sub_mem _
    (AddSubgroup.sub_mem _ (C.residual_grade h w hx) (Model.d_grade (C.homotopy_grade h w hx)))
    (AddSubgroup.zsmul_mem _ ?_ _)
  cases m with
  | zero =>
    rw [Model.grade_zero, AddSubgroup.mem_bot] at hx
    rw [hx, map_zero, map_zero]
    exact AddSubgroup.zero_mem _
  | succ m =>
    rw [Nat.succ_add]
    exact C.homotopy_grade h w (Model.d_grade hx)

private theorem answer_mask (h : C.Eval E) (w : W k) (S : Set (C.A w)) {x}
    (hx : x ∈ (C.D w).grade m) :
    ((C.Q w).keep S).linear (C.answer E k w x) =
      C.answer E k w (((C.P w).keep S).linear x) := by
  rw [answer_apply, answer_apply, map_sub, map_sub, map_zsmul,
    C.residual_mask h w S hx, ← ((C.Q w).keep S).commute, C.homotopy_mask h w S hx,
    ((C.P w).keep S).commute, C.homotopy_mask h w S (grade_down hx)]

/-- The sign in a face term is that of the preceding parameter degree. -/
private theorem bound_answer (E : ∀ k, C.Ops k) (w : W k) (x : (C.D w).A) :
    C.bound (C.answer E) k w x =
      C.bound E k w x - (C.L w).d (C.bound (C.homotopy E) k w x) +
      (-1 : ℤ)^k • C.bound (C.homotopy E) k w ((C.D w).d x) := by
  cases k with
  | zero => simp
  | succ k =>
    have hd : C.delta (C.residual E k) = C.delta (E k) := by
      change C.bound (C.residual E) (k+1) = C.bound E (k+1)
      rw [C.residual_eq, map_sub, C.bound_sq, sub_zero]
    simp only [bound_succ, answer, map_sub, map_zsmul, hd, Pi.sub_apply, Pi.smul_apply,
      AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, C.delta_post, C.delta_pre,
      pow_succ, mul_neg_one, neg_smul, ← sub_eq_add_neg]

private theorem residual_diff (h : C.Eval E) (w : W k) {x} (hx : x ∈ (C.D w).grade m) :
    (C.L w).d (C.residual E k w x) -
      (-1 : ℤ)^k • C.residual E k w ((C.D w).d x) = C.bound (C.answer E) k w x := by
  rw [C.bound_answer, C.residual_eq]
  simp only [Pi.sub_apply, AddMonoidHom.sub_apply, map_sub, h.eq w hx, smul_sub]
  abel

private theorem answer_eq (h : C.Eval E) (w : W k) {x} (hx : x ∈ (C.D w).grade m) :
    (C.L w).d (C.answer E k w x) =
      C.bound (C.answer E) k w x + (-1 : ℤ)^k • C.answer E k w ((C.D w).d x) := by
  apply sub_eq_iff_eq_add.mp
  exact (diff_cancel (C.residual E k w) (C.homotopy E k w) (C.answer E k w)
    ((-1 : ℤ)^k) (C.answer_apply E w) x).trans (C.residual_diff h w hx)

private theorem answer_zero (h : C.Eval E) (w : W k) {x} (hp : m+k ≤ p)
    (hx : x ∈ (C.D w).grade m) (hm : (C.P w).Mixed x)
    (hz : C.bound (C.answer E) k w x = 0) : C.answer E k w x = 0 := by
  rw [C.answer_apply]
  refine diff_zero (D := C.D w) (C.contract w) (C.residual E k w) ((-1 : ℤ)^k)
    (C.residual_grade h w hx) ?_ hp ((C.residual_diff h w hx).trans hz)
  intro a
  rw [C.residual_mask h w {a} hx, hm a, map_zero]

private theorem answer_mixed (h : C.Eval E) (w : W k) {x} (hp : m+k ≤ p)
    (hx : x ∈ (C.D w).grade m) (hm : (C.P w).Mixed x) : C.answer E k w x = 0 := by
  induction k with
  | zero => exact C.answer_zero h w hp hx hm rfl
  | succ k ih =>
    apply C.answer_zero h w hp hx hm
    rw [bound_succ]
    refine C.delta_mixed ?_ w hx hm
    intro v z hz hmix
    exact ih v (by omega) hz hmix

private theorem homotopy_single (h : C.Eval E) (w : W k) (a : C.A w)
    {x} (hx : x ∈ (C.D w).grade m) (hs : ((C.P w).keep {a}).linear x = x) :
    C.homotopy E k w x = 0 := by
  have ht := (C.contract w).single a (C.residual_grade h w hx)
  rw [C.residual_mask h w {a} hx, hs] at ht
  exact ht

private theorem answer_single (h : C.Eval E) (w : W 0) (a : C.A w)
    {x} (hx : x ∈ (C.D w).grade m) (hs : ((C.P w).keep {a}).linear x = x) :
    C.answer E 0 w x = E 0 w x := by
  have hd : ((C.P w).keep {a}).linear ((C.D w).d x) = (C.D w).d x := by
    rw [← ((C.P w).keep {a}).commute, hs]
  rw [C.answer_apply, C.homotopy_single h w a hx hs,
    C.homotopy_single h w a (grade_down hx) hd, map_zero, smul_zero, sub_zero, sub_zero]
  rfl

/-- The corrected evaluations have the original boundary law in every grade,
annihilate mixed inputs through total degree p, and agree on a single atom
at parameter degree zero. -/
theorem correct (h : C.Eval E) : ∃ A, C.Corrected E A := by
  refine ⟨C.answer E, ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · exact fun w _ hx => C.answer_grade h w hx
  · exact fun w S _ hx => C.answer_mask h w S hx
  · exact fun w _ hx => C.answer_eq h w hx
  · exact fun w _ hp hx hm => C.answer_mixed h w hp hx hm
  · exact fun w a _ hx hs => C.answer_single h w a hx hs

end Carrier
end HTRange.R

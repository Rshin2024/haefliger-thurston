import FiniteCritical.OverlapBase

/-!
# Controlling the moving arguments in the conjugated product

The functions fragment, transport, path and argument are respectively
V_i, g_i V_i g_i⁻¹, Φ_i and T_i of (17). Indices i : Fin N start at zero.
-/

noncomputable section
namespace Critical.Overlap
open Set Metric

variable {X : Type*} {N r : ℕ}
variable (g : Fin N → X ≃ X) (Q : Fin (N+1) → X ≃ X)

def fragment (Q : Fin (N+1) → X ≃ X) (i : Fin N) : X ≃ X :=
  (Q i.castSucc).symm.trans (Q i.succ)

def transport (i : Fin N) : X ≃ X :=
  ((g i).symm.trans (fragment Q i)).trans (g i)

def path : Fin (N+1) → X ≃ X :=
  Fin.induction (motive := fun _ => X ≃ X) (Equiv.refl X)
    (fun i P => P.trans (transport g Q i))

@[simp] lemma path_zero : path g Q 0 = Equiv.refl X :=
  Fin.induction_zero (motive := fun _ => X ≃ X) (Equiv.refl X)
    (fun i P => P.trans (transport g Q i))

lemma path_succ (i : Fin N) :
    path g Q i.succ = (path g Q i.castSucc).trans (transport g Q i) :=
  Fin.induction_succ (motive := fun _ => X ≃ X) (Equiv.refl X)
    (fun j P => P.trans (transport g Q j)) i

def argument (i : Fin N) (x : X) : X :=
  (Q i.castSucc).symm ((g i).symm (path g Q i.castSucc x))

theorem path_at_argument (i : Fin N) (x : X) :
    path g Q i.succ x = g i (Q i.succ (argument g Q i x)) := by
  rw [path_succ]; rfl

theorem previous_at_argument (i : Fin N) (x : X) :
    path g Q i.castSucc x = g i (Q i.castSucc (argument g Q i x)) := by
  simp [argument]

variable {g Q} {E : Set X}

lemma fragment_fixed (hf : ∀ i x, x ∉ E → Q i x = x) (i : Fin N) {x : X}
    (hx : x ∉ E) : fragment Q i x = x := by
  have h : (Q i.castSucc).symm x = x := (Equiv.symm_apply_eq _).mpr (hf _ _ hx).symm
  simpa only [fragment, Equiv.trans_apply, h] using hf i.succ x hx

lemma path_fixed (hf : ∀ i x, x ∉ E → Q i x = x) {x : X}
    (hx : ∀ i, x ∉ g i '' E) (j : Fin (N+1)) : path g Q j x = x := by
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
    have he : (g i).symm x ∉ E := fun e => hx i ⟨_,e,Equiv.apply_symm_apply ..⟩
    rw [path_succ, Equiv.trans_apply, ih]
    exact (congrArg (g i) (fragment_fixed hf i he)).trans (Equiv.apply_symm_apply ..)

section Metric
variable [MetricSpace X] {L C ε D : ℝ}

/-- Pointwise hypotheses from (12), convexity of the rows and smallness
of the derivatives of Q - id. -/
structure Control (g : Fin N → X ≃ X) (Q : Fin (N+1) → X ≃ X)
    (E : Set X) (r : ℕ) (L C ε : ℝ) : Prop where
  order : 1 ≤ r
  maps : BiLip g L
  coeff : 0 ≤ C
  size : 0 ≤ ε
  inverse : ∀ j x y, dist ((Q j).symm x) ((Q j).symm y) ≤ L * dist x y
  offset : ∀ j y, dist (Q j y) y ≤ C * ε * depth E y ^ r
  piece : ∀ i : Fin N, ∀ y, dist (Q i.succ y) (Q i.castSucc y) ≤ C * ε * depth E y ^ r

lemma Control.fixed (h : Control g Q E r L C ε) (j : Fin (N+1)) (x : X) (hx : x ∉ E) :
    Q j x = x := by
  have t := h.offset j x
  rw [depth_zero hx, zero_pow (Nat.ne_of_gt h.order), mul_zero] at t
  exact dist_le_zero.mp t

lemma Control.transported_fixed (h : Control g Q E r L C ε)
    {B : Set X} (hs : ∀ i, g i '' E ⊆ B) (j : Fin (N+1)) {x : X} (hx : x ∉ B) :
    path g Q j x = x :=
  path_fixed h.fixed (fun i e => hx (hs i e)) j

def stepCost (r : ℕ) (L C : ℝ) := L*C*2^r

def argumentCost (N r : ℕ) (L C : ℝ) := L*(L*N*stepCost r L C + C)

/-- The subsequent estimates never divide by R. -/
def ratio (N r : ℕ) (L C ε D : ℝ) := argumentCost N r L C * ε * D^(r-1)

lemma argumentCost_nonneg (hL : 0 < L) (hC : 0 ≤ C) :
    0 ≤ argumentCost N r L C := by unfold argumentCost stepCost; positivity

lemma ratio_nonneg (hL : 0 < L) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hD : 0 ≤ D) :
    0 ≤ ratio N r L C ε D := by unfold ratio argumentCost stepCost; positivity

lemma ratio_bound {R : ℝ} (hr : 1 ≤ r) (hL : 0 < L) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (hR : 0 ≤ R) (hD : R ≤ D) :
    argumentCost N r L C * ε * R^r ≤ ratio N r L C ε D * R := by
  have ho : R ^ r = R ^ (r-1) * R := by
    rw [← pow_succ, Nat.sub_add_cancel hr]
  rw [ho, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hR
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR hD (r-1))
    (mul_nonneg (argumentCost_nonneg hL hC) hε)

variable [NeZero N]

lemma Control.step_argument (h : Control g Q E r L C ε)
    {x : X} (i : Fin N)
    (ih : dist (path g Q i.castSucc x) x ≤
        i.castSucc.val * stepCost r L C * ε * radius g E x ^ r) :
    dist (argument g Q i x) ((g i).symm x) ≤
      argumentCost N r L C * ε * radius g E x ^ r := by
  let y := (g i).symm x
  let W := (g i).symm (path g Q i.castSucc x)
  let R := radius g E x
  have hL := h.maps.pos
  have hc := h.coeff
  have he := h.size
  have hp : 0 ≤ R := radius_nonneg ..
  have hd : 0 ≤ stepCost r L C := by unfold stepCost; positivity
  have hm : dist (path g Q i.castSucc x) x ≤ N * stepCost r L C * ε * R ^ r := by
    apply ih.trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr i.isLt.le) hd) he) (pow_nonneg hp _)
  have hw : dist W y ≤ L * (N * stepCost r L C * ε * R ^ r) :=
    (h.maps.rev i _ _).trans (mul_le_mul_of_nonneg_left hm hL.le)
  have hq : dist y (Q i.castSucc y) ≤ C * ε * R ^ r := by
    rw [dist_comm]
    apply (h.offset _ _).trans
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (depth_nonneg _ _) (depth_le_radius g E x i) _) (mul_nonneg hc he)
  calc
    _ = dist ((Q i.castSucc).symm W) ((Q i.castSucc).symm (Q i.castSucc y)) := by
      rw [Equiv.symm_apply_apply]; rfl
    _ ≤ L * dist W (Q i.castSucc y) := h.inverse _ _ _
    _ ≤ L * (L * (N * stepCost r L C * ε * R^r) + C * ε * R^r) :=
      mul_le_mul_of_nonneg_left ((dist_triangle _ y _).trans (add_le_add hw hq)) hL.le
    _ = _ := by change _ = argumentCost N r L C * ε * R ^ r; unfold argumentCost; ring

lemma Control.step_increment (h : Control g Q E r L C ε) {x : X} (i : Fin N)
    (ht : dist (argument g Q i x) ((g i).symm x) ≤ radius g E x) :
    dist (path g Q i.succ x) (path g Q i.castSucc x) ≤
      stepCost r L C * ε * radius g E x ^ r := by
  let t := argument g Q i x
  have hd : depth E t ≤ 2 * radius g E x := by
    apply (depth_step E t ((g i).symm x)).trans
    rw [two_mul]
    exact add_le_add (depth_le_radius g E x i) ht
  rw [path_at_argument, previous_at_argument]
  calc
    _ ≤ L * dist (Q i.succ t) (Q i.castSucc t) := h.maps.fwd _ _ _
    _ ≤ L * (C * ε * depth E t ^ r) := mul_le_mul_of_nonneg_left
      (h.piece i t) h.maps.pos.le
    _ ≤ L * (C * ε * (2 * radius g E x)^r) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (depth_nonneg _ _) hd _)
        (mul_nonneg h.coeff h.size)) h.maps.pos.le
    _ = _ := by rw [mul_pow]; unfold stepCost; ring

/-- The movement induction applies to every prefix of the actual product. -/
theorem Control.prefix_bound (h : Control g Q E r L C ε)
    (hD : ∀ x, depth E x ≤ D) (hs : ratio N r L C ε D ≤ 1)
    (x : X) (j : Fin (N+1)) :
    dist (path g Q j x) x ≤ j.val * stepCost r L C * ε * radius g E x ^ r := by
  induction j using Fin.induction with
  | zero => simp
  | succ i ih =>
    have hp := radius_nonneg g E x
    have ht := (h.step_argument i ih).trans
      (ratio_bound h.order h.maps.pos h.coeff h.size hp (radius_le g hD x))
    have ht' : dist (argument g Q i x) ((g i).symm x) ≤ radius g E x :=
      ht.trans ((mul_le_mul_of_nonneg_right hs hp).trans (one_mul _).le)
    apply (dist_triangle _ (path g Q i.castSucc x) _).trans
    apply (add_le_add (h.step_increment i ht') ih).trans
    simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add_one]
    exact le_of_eq (by ring)

/-- Formula (20), including the degenerate case R=0. -/
theorem Control.movement (h : Control g Q E r L C ε)
    (hD : ∀ x, depth E x ≤ D) (hs : ratio N r L C ε D ≤ 1)
    (x : X) (i : Fin N) :
    dist (argument g Q i x) ((g i).symm x) ≤
      argumentCost N r L C * ε * radius g E x ^ r :=
  h.step_argument i (h.prefix_bound hD hs x i.castSucc)

theorem Control.movement_ratio (h : Control g Q E r L C ε)
    (hD : ∀ x, depth E x ≤ D) (hs : ratio N r L C ε D ≤ 1)
    (x : X) (i : Fin N) :
    dist (argument g Q i x) ((g i).symm x) ≤
      ratio N r L C ε D * radius g E x :=
  (h.movement hD hs x i).trans
    (ratio_bound h.order h.maps.pos h.coeff h.size (radius_nonneg ..) (radius_le g hD x))

theorem Control.zero_case (h : Control g Q E r L C ε)
    (hD : ∀ x, depth E x ≤ D) (hs : ratio N r L C ε D ≤ 1)
    {x : X} (hx : radius g E x = 0) (i : Fin N) :
    argument g Q i x = (g i).symm x := by
  have a := h.movement_ratio hD hs x i
  rw [hx,mul_zero] at a
  exact dist_le_zero.mp a

end Metric
end Critical.Overlap

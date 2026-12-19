import EvaluationPostShift
import EvaluationPostLength
/-!
# Explicit polynomial budgets at variable radius
-/
noncomputable section
namespace HaefligerThurston.Post
open Evaluation Width Smooth Rapid
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {a : Radius} {u w : Param} {x y g : GroupOf ι} {r L e d : ℕ}
  {M : ℕ → ℝ} {B : ℕ → Param → ℝ}

structure Envelope where
  P : ℕ
  A : ℕ → ℕ
  C : ℕ → ℝ
  nn : ∀ r, 0 ≤ C r

def Envelope.cost (q : Envelope) (u w : Param) (r : ℕ) (m : ℝ) :=
  q.C r * w.val⁻¹^(q.A r) * u.val⁻¹^q.P * (1+m)

def Envelope.Holds (q : Envelope) (u w : Param) (M : ℕ → ℝ) (g : GroupOf ι) :=
  ∀ r, gauge g r ≤ q.cost u w r (M r)

structure Inputs (a : Radius) (u : Param) (L e : ℕ) (M : ℕ → ℝ) (x y : GroupOf ι) : Prop where
  left : Inside x.val a.val
  right : Inside y.val a.val
  first : gauge x L ≤ u.val^5
  second : gauge y L ≤ u.val^5
  high : ∀ r, gauge x (r-e) ≤ M r ∧ gauge y (r-e) ≤ M r

omit [DecidableEq ι] in
lemma Inputs.unit (a : Radius) (u : Param) (L e : ℕ) {M : ℕ → ℝ} (hm : ∀ r, 0 ≤ M r) :
    Inputs (ι:=ι) a u L e M 1 1 := by
  have h : gauge (1:GroupOf ι) L ≤ u.val^5 := by rw [gauge_one];exact pow_nonneg u.property.1.le _
  exact ⟨fun _ _ => rfl,fun _ _ => rfl,h,h,fun r => by rw [gauge_one];exact ⟨hm _,hm _⟩⟩

omit [DecidableEq ι] in
lemma Inputs.nn (h : Inputs a u L e M x y) (r : ℕ) : 0 ≤ M r :=
  (gauge_nn ..).trans (h.high r).1

lemma normalized_price (u : Param) {z : ℝ} (_hz : 0 ≤ z) (r : ℕ) :
    1 + (u.val^4)⁻¹ * (2^(r:ℕ)*z) ≤ u.val⁻¹^4 * (2:ℝ)^r * (1+z) := by
  rw [←inv_pow,mul_add _ (1:ℝ),mul_one,mul_assoc]
  exact add_le_add (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (Cheap.width u))
    (one_le_pow₀ (by norm_num))) le_rfl

omit [DecidableEq ι] in
lemma front_exists (d : ℕ) (hB : Price B) :
    ∃ q : Envelope, q.P = d+4 ∧ ∀ r (u w : Param) z, 0 ≤ z →
      2 * (B r w * u.val⁻¹^d * (1+(u.val^4)⁻¹ * (2^r*z))) ≤ q.cost u w r z := by
  choose C hc A h using fun r => (hB r).2
  let q : Envelope := ⟨d+4,A,fun r => 2*C r*2^r,fun r => by have := hc r;positivity⟩
  refine ⟨q,rfl,fun r u w z hz => ?_⟩
  have hu := zero_le_one.trans (Cheap.width u)
  have hw := zero_le_one.trans (Cheap.width w)
  have hc' := hc r
  have hb := (hB r).nn w
  have ht := u.property.1
  apply le_trans _ (le_of_eq (show 2 * (C r * w.val⁻¹^(A r) * u.val⁻¹^d *
      (u.val⁻¹^4 * 2^r * (1+z))) = q.cost u w r z by
      unfold Envelope.cost q;dsimp; rw [pow_add];ring))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (h r w) (by positivity))
    (normalized_price u hz r) (by positivity) (by positivity)

lemma Inputs.pay {q : Envelope} (h : Inputs a u L e M x y)
    (front : ∀ r (u w : Param) z, 0 ≤ z →
      2 * (B r w * u.val⁻¹^d * (1+(u.val^4)⁻¹ * (2^r*z))) ≤ q.cost u w r z)
    (hg : Shifted e d B (a.inward u w x y) g) :
    q.Holds u w M (zoom a.val a.pos g) := by
  intro r
  have hm := h.nn r
  have hu := u.property.1
  have hh := Radius.high (u:=u) (w:=w) h.left h.right (h.high r).1 (h.high r).2
  have hi : High (data (a.inward u w x y)) 1 (r-e) 0 (1 + (u.val^4)⁻¹ * (2^r * M r)) :=
    fun i v => (hh i v).enlarge zero_le_one
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.sub_le r e)) hm)
        (by positivity : 0 ≤ (u.val^4)⁻¹)).trans (le_add_of_nonneg_left zero_le_one))
  exact (zoom_out a.property.1 a.property.2 g r).trans
    ((mul_le_mul_of_nonneg_left (hg r _ (le_add_of_nonneg_right (by positivity)) hi)
      (by norm_num : (0:ℝ) ≤ 2)).trans (front r u w _ hm))

def Base (a : Radius) (u w : Param) (r : ℕ) (H : GroupOf ι → Prop) (g : GroupOf ι) :=
  Inside g.val (a.val+4*w.val) ∧ gauge g (r+1) ≤ Real.sqrt u.val ∧ H g

def Small (a : Radius) (u w : Param) (r n : ℕ) (g : GroupOf ι) :=
  Inside g.val (a.val+4*w.val) ∧ gauge g r ≤ u.val^(n-1)

omit [DecidableEq ι] in
lemma Base.original {H : GroupOf ι → Prop} (h : Inputs a u L e M x y)
    (hr : r+1 ≤ L) (hx : H x) (w : Param) : Base a u w r H x := by
  have hw := w.property.1
  refine ⟨inside_enlarge h.left (by linarith),?_,hx⟩
  apply (gauge_mono x hr).trans (h.first.trans ?_)
  apply Real.le_sqrt_of_sq_le
  rw [←pow_mul]
  simpa only [pow_one] using pow_le_pow_of_le_one u.property.1.le u.property.2
    (show 1 ≤ 5*2 by decide)

end HaefligerThurston.Post

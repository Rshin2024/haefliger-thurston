import EvaluationPostEnvelope
/-!
# A finite threshold valid at all radii between one and two
-/
noncomputable section
namespace HaefligerThurston.Post
open Width Evaluation Smooth Rapid Filter
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r n e d : ℕ}
  {u w : Param} {a : Radius} {x y g : GroupOf ι} {M : ℕ → ℝ} {B : ℕ → Param → ℝ}

structure Gate (r : ℕ) where
  L : ℕ
  A : ℕ
  δ : ℝ
  enough : r+1 ≤ L
  power : 1 ≤ A
  pos : 0 < δ
  small : δ ≤ 1

def Gate.Valid (q : Gate r) (u w : Param) := u.val * w.val⁻¹^q.A ≤ q.δ

lemma Gate.fits {q : Gate r} (h : q.Valid u w) : u.val ≤ w.val := by
  have e := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (Cheap.width w) q.power)
    u.property.1.le).trans (h.trans q.small)
  rw [pow_one,←div_eq_mul_inv,div_le_iff₀ w.property.1,one_mul] at e
  exact e

lemma Gate.time {q : Gate r} (h : q.Valid u w) : u.val ≤ q.δ :=
  (le_mul_of_one_le_right u.property.1.le (one_le_pow₀ (Cheap.width w))).trans h

theorem threshold (r e : ℕ) {P : Batch ι → Prop} (h : ∀ᶠ p in near ι, P p) :
    ∃ q : Gate r, ∀ (a : Radius) (u w : Param), q.Valid u w →
      ∀ M x y, Inputs a u q.L e M x y → P (a.inward u w x y) := by
  obtain ⟨L,c,hc,he⟩ := near_iff.mp h
  let l := max (r+1) L
  obtain ⟨C,hC,A,hA⟩ := (hc.add (Cheap.const (by positivity : 0 ≤ (2:ℝ)^l))).2
  let q : Gate r := ⟨l,max A 1,1/(C+1),le_max_left ..,le_max_right ..,
    by positivity,by rw [div_le_iff₀ (by positivity),one_mul];linarith⟩
  refine ⟨q,fun a u w hu M x y hxy => ?_⟩
  have hw := Cheap.width w
  have hm : u.val * (c w+2^l) ≤ 1 := by
    have h₁ := (hA w).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hw (le_max_left A 1)) hC)
    have h₂ : u.val*w.val⁻¹^(max A 1) ≤ 1/(C+1) := hu
    rw [le_div_iff₀ (by positivity)] at h₂
    have hz := mul_nonneg u.property.1.le (zero_le_one.trans (one_le_pow₀ hw (n:=max A 1)))
    apply (mul_le_mul_of_nonneg_left h₁ u.property.1.le).trans
    linarith
  rw [mul_add] at hm
  have ha := mul_nonneg u.property.1.le (hc.nn w)
  have hb := mul_nonneg u.property.1.le (show 0 ≤ (2:ℝ)^l by positivity)
  have hsmall : 2^l * u.val ≤ 1 := by linarith
  apply he
  · exact (Radius.low hxy.left hxy.right hxy.first hxy.second hsmall).down (le_max_right _ _)
  · change u.val * c w ≤ 1
    linarith

omit [DecidableEq ι] in
lemma radius_fine (h : Fine n r (a.inward u w x y) g) (hw : u.val ≤ w.val) :
    Small a u w r n (zoom a.val a.pos g) :=
  ⟨Radius.expand_inside hw a h.1,(zoom_out a.property.1 a.property.2 g r).trans h.2⟩

lemma radius_strong {q : Envelope} {H : GroupOf ι → Prop}
    (h : Strong e d B r (a.inward u w x y) g)
    (hw : u.val ≤ w.val) {L : ℕ} (hin : Inputs a u L e M x y)
    (front : ∀ r (u w : Param) z, 0 ≤ z →
      2 * (B r w * u.val⁻¹^d * (1+(u.val^4)⁻¹ * (2^r*z))) ≤ q.cost u w r z)
    (accept : ∀ z, Inside z.val (a.val+4*w.val) → gauge z (r+1) ≤ Real.sqrt u.val →
      q.Holds u w M z → H z) :
    Base a u w r H (zoom a.val a.pos g) := by
  have ha := Radius.expand_inside hw a (g:=g) h.1
  have hb : gauge (zoom a.val a.pos g) (r+1) ≤ Real.sqrt u.val :=
    (zoom_out a.property.1 a.property.2 g _).trans h.2.1
  exact ⟨ha,hb,accept _ ha hb (hin.pay front h.2.2)⟩

end HaefligerThurston.Post

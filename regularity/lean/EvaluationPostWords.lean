import EvaluationPostDecay
/-!
# Stability of finite word identities under consistent smoothing

Closeness is measured by an actual group quotient. A left quotient
requires the inverse of a reference map, controlled in one extra order.
-/
noncomputable section
namespace HaefligerThurston.Post
open Rapid Smooth Filter Set Evaluation
open scoped ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    {G F H I : Family ι}

def Gap (n : ℕ) (G F : Family ι) :=
  ∀ r, ∃ c, Cheap c ∧ ∀ᶠ p in near ι,
    Rapid.Size (Rapid.act (G p) - Rapid.act (F p)) r (c p.w * p.u.val^n)

def Same (n : ℕ) (G F : Family ι) := Decay n (G⁻¹*F)

lemma Gap.symm (h : Gap n G F) : Gap n F G := by
  intro r
  obtain ⟨c,hc,e⟩ := h r
  refine ⟨c,hc,?_⟩
  filter_upwards [e] with p hp
  intro x i hi
  rw [←neg_sub,iteratedFDeriv_neg,Pi.neg_apply,norm_neg]
  exact hp x i hi

lemma Gap.rel (h : Gap n G 1) : Decay n G := by
  intro r
  obtain ⟨c,hc,e⟩ := h r
  exact ⟨c,hc,by filter_upwards [e] with p hp;exact gauge_le hp⟩

lemma Gap.quot (h : Gap n G F) (k : Decay 1 F) : Decay n (G*F⁻¹) := by
  intro r
  obtain ⟨c,hc,e⟩ := h r
  refine ⟨_,(Cheap.const (show 0 ≤ (r.factorial:ℝ)*2^r by positivity)).mul hc,?_⟩
  filter_upwards [e,k.inv.low r] with p hp hq
  apply gauge_le
  have he : move ((G*F⁻¹) p) = (Rapid.act (G p) - Rapid.act (F p)) ∘ Rapid.act ((F p)⁻¹) := by
    funext y
    change (G p) • ((F p)⁻¹ • y) - y =
      (G p) • ((F p)⁻¹ • y) - (F p) • ((F p)⁻¹ • y)
    rw [smul_inv_smul]
  rw [he]
  intro x
  have a : Rapid.Size (move ((F p)⁻¹)) r 1 := (gauge_size _ _).mono le_rfl hq
  apply (Rapid.At.compose ((Rapid.smooth _).sub (Rapid.smooth _)) (hp _) (a x)).mono le_rfl
  rw [show (1:ℝ)+1=2 by norm_num]
  exact le_of_eq (by ring)

lemma Same.of_gap (hn : 0 < n) (hg : Decay 1 G) (h : Gap n G F) : Same n G F := by
  cases n with
  | zero => omega
  | succ n =>
    have he := (h.symm.quot hg).conj hg.inv
    rw [inv_inv] at he
    unfold Same
    exact (show G⁻¹ * (F*G⁻¹) * G = G⁻¹*F by group) ▸ he

lemma Same.trans (hn : 0 < n) (h : Same n G F) (k : Same n F H) : Same n G H := by
  cases n with
  | zero => omega
  | succ n =>
    unfold Same at *
    have e := h.mul k
    simpa [mul_assoc] using e

lemma Same.symm (h : Same (n+1) G F) : Same (n+1) F G := by
  unfold Same at *
  simpa only [mul_inv_rev,inv_inv] using h.inv

lemma Same.inv (h : Same (n+1) G F) (k : Decay 1 G) : Same (n+1) G⁻¹ F⁻¹ := by
  unfold Same at *
  have he := h.inv.conj k
  rw [show G * (G⁻¹*F)⁻¹ * G⁻¹ = G*F⁻¹ by group] at he
  rwa [inv_inv]

lemma Same.mul (h : Same (n+1) G F) (k : Same (n+1) H I) (hr : Decay 1 H) :
    Same (n+1) (G*H) (F*I) := by
  unfold Same at *
  have he := (h.conj hr.inv).mul k
  rwa [show (G*H)⁻¹*(F*I) = H⁻¹*(G⁻¹*F)*(H⁻¹)⁻¹*(H⁻¹*I) by group]

lemma Decay.word {L : Type} {a : L → Family ι} (h : ∀ i, Decay 1 (a i))
    (w : FreeGroup L) : Decay 1 (FreeGroup.lift a w) := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [map_one]; exact Decay.one _ _
  | of i => rw [FreeGroup.lift_apply_of];exact h _
  | inv_of _ k => rw [map_inv];exact k.inv
  | mul _ _ h k => rw [map_mul];exact h.mul k

lemma Same.word {L : Type} {a b : L → Family ι} (hn : 0 < n)
    (h : ∀ i, Same n (a i) (b i)) (e : ∀ i, Decay 1 (a i))
    (w : FreeGroup L) : Same n (FreeGroup.lift a w) (FreeGroup.lift b w) := by
  cases n with
  | zero => omega
  | succ n =>
    induction w using FreeGroup.induction_on with
    | C1 => simp only [Same,map_one,inv_one,one_mul];exact Decay.one _ _
    | of i => rw [FreeGroup.lift_apply_of,FreeGroup.lift_apply_of];exact h _
    | inv_of i k => rw [map_inv,map_inv];exact k.inv (Decay.word e _)
    | mul u v k l => rw [map_mul,map_mul];exact k.mul l (Decay.word e _)

end HaefligerThurston.Post

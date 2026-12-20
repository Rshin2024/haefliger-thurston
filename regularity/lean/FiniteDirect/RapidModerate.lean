import FiniteDirect.RapidRate

/-! Charts whose derivative cost is at most exponential in the weight.
This includes any fixed diffeomorphism, and polynomially growing charts
for logarithmic weights. -/
noncomputable section
namespace FiniteOrderTools.Rapid
open FiniteOrderTools.Assembly Filter Metric Real
open scoped ContDiff
variable {E I J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {w a b : I → ℝ} {x y : I → Diff E}

def Moderate (w : I → ℝ) (a : I → ℝ) :=
  (∀ i, 0 ≤ a i) ∧ ∃ c d : ℝ, 0 ≤ c ∧ 0 ≤ d ∧ ∀ i, a i ≤ c * exp (d * w i)

namespace Moderate
lemma const (w : I → ℝ) {c : ℝ} (hc : 0 ≤ c) : Moderate w (fun _ => c) :=
  ⟨fun _ => hc,c,0,hc,le_rfl,fun _ => by simp⟩

lemma one (w : I → ℝ) : Moderate w 1 := const w zero_le_one

lemma mul (h : Moderate w a) (k : Moderate w b) : Moderate w (a*b) := by
  obtain ⟨p,c,d,hc,hd,f⟩ := h
  obtain ⟨q,e,r,he,hr,g⟩ := k
  refine ⟨fun i => mul_nonneg (p i) (q i),c*e,d+r,by positivity,by positivity,fun i => ?_⟩
  apply (mul_le_mul (f i) (g i) (q i) (by positivity)).trans
  rw [add_mul,exp_add]
  apply le_of_eq;ring

lemma pow (h : Moderate w a) (n : ℕ) : Moderate w (a^n) := by
  induction n with
  | zero => rw [pow_zero];exact one w
  | succ n ih => rw [pow_succ];exact ih.mul h

lemma add_one (h : Moderate w a) (wn : ∀ i, 0 ≤ w i) : Moderate w (a+1) := by
  obtain ⟨p,c,d,hc,hd,f⟩ := h
  refine ⟨fun i => add_nonneg (p i) zero_le_one,c+1,d,by positivity,hd,fun i => ?_⟩
  rw [add_mul,one_mul]
  exact add_le_add (f i) (one_le_exp_iff.mpr (mul_nonneg hd (wn i)))

lemma along {v : J → ℝ} (h : Moderate w a) (f : J → I) (l : ∀ j, w (f j) ≤ v j) :
    Moderate v (a ∘ f) := by
  obtain ⟨p,c,d,hc,hd,g⟩ := h
  exact ⟨fun _ => p _,c,d,hc,hd,fun j => (g (f j)).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (l j) hd)) hc)⟩

lemma of_rate (wn : ∀ i, 0 ≤ w i) (h : Rates.Rapid w a) (p : ∀ i, 0 ≤ a i) :
    Moderate w a := by
  obtain ⟨c,hc,u⟩ := rate_bounded wn h
  exact ⟨p,c,0,hc,le_rfl,fun i => by simpa using u i⟩

lemma cost (h : Moderate w a) (k : Rates.Rapid w b) (p : ∀ i, 0 ≤ b i) :
    Rates.Rapid w (a*b) := by
  obtain ⟨_,c,d,hc,hd,f⟩ := h
  exact k.cost hc hd (fun i => mul_le_mul_of_nonneg_right (f _) (p i))

end Moderate

theorem loss_rapid (wn : ∀ i, 0 ≤ w i) (h : Moderate w a) (k : Moderate w b)
    {e : I → ℝ} (r : Rates.Rapid w e) (p : ∀ i, 0 ≤ e i) (n : ℕ) :
    Rates.Rapid w (fun i => loss n (a i) (b i) (e i)) := by
  have m := Moderate.of_rate wn r p
  have s := (((Moderate.const w (Nat.cast_nonneg (α:=ℝ) n.factorial)).mul
    (((Moderate.const w (cost_nonneg n)).mul h).mul ((m.add_one wn).pow n))).mul
      ((k.add_one wn).pow n)).cost r p
  apply s.smaller
  intro i
  simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.pow_apply,loss]
  exact le_of_eq (by ring)

def Controlled (w : I → ℝ) (D : Set E) (g : I → Diff E) :=
  ∀ n, ∃ a b : I → ℝ, Moderate w a ∧ Moderate w b ∧
    (∀ i, ∀ y ∈ D, At (fderiv ℝ (act (g i))) n y (a i)) ∧
    (∀ i, ∀ y ∈ D, At (fderiv ℝ (act (g i)⁻¹)) n (act (g i) y) (b i))

variable {D : Set E} {g : I → Diff E}

lemma Controlled.const [ProperSpace E] (w : I → ℝ) (D : Set E) (u : Diff E) :
    Controlled w D (fun _ => u) := by
  intro n
  obtain ⟨a,ha,h⟩ := bounded_action u n
  obtain ⟨b,hb,k⟩ := bounded_action u⁻¹ n
  exact ⟨_,_,Moderate.const w ha,Moderate.const w hb,fun _ z _ => h z,fun _ z _ => k _⟩

lemma Controlled.along {v : J → ℝ} (h : Controlled w D g) (f : J → I)
    (l : ∀ j, w (f j) ≤ v j) : Controlled v D (g ∘ f) := by
  intro n
  obtain ⟨a,b,ha,hb,u,z⟩ := h n
  exact ⟨_,_,ha.along f l,hb.along f l,fun j => u (f j),fun j => z (f j)⟩

lemma Decays.conjugate (h : Decays w x) (wn : ∀ i, 0 ≤ w i)
    (hd : IsClosed D) (hc : Convex ℝ D) (hs : ∀ i, Fixes D (x i))
    (k : Controlled w D g) : Decays w (g*x*g⁻¹) := by
  intro n
  obtain ⟨e,r,he⟩ := h n
  obtain ⟨a,b,ha,hb,H,L⟩ := k n
  exact ⟨_,loss_rapid wn ha hb r (fun i => (he i).nonneg) n,
    fun i => (he i).conjugate _ hd hc (hs i) (ha.1 i) (hb.1 i) (H i) (L i)⟩

lemma Both.conjugate (h : Both w x) (wn : ∀ i, 0 ≤ w i)
    (hd : IsClosed D) (hc : Convex ℝ D) (hs : ∀ i, Fixes D (x i))
    (k : Controlled w D g) : Both w (g*x*g⁻¹) := by
  refine ⟨h.1.conjugate wn hd hc hs k,?_⟩
  rw [mul_inv_rev,mul_inv_rev,inv_inv,←mul_assoc]
  exact h.2.conjugate wn hd hc (fun i => (hs i).inv) k

end FiniteOrderTools.Rapid

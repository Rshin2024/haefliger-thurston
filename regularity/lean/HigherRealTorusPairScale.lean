import HigherRealTorusManaged

/-! Comparing actual torus maps in the short lift chart. We work
with the selected lifts, including for every intermediate product. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Filter Scene Fourier Fourier.Tower AffinePlot.Sheets Prefix.Torus

variable {ι Ω : Type} [Fintype ι] [Scene Ω]
  {n m d : ℕ} {g f l h : Ω → Lifts ι}

def NearAt (n : ℕ) (g f : Ω → Lifts ι) :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ x in stage,
    Near ((clock x).val^n * A) (action (g x)) (action (f x))

namespace NearAt

lemma refl (n : ℕ) (g : Ω → Lifts ι) : NearAt n g g :=
  ⟨0,le_rfl,Eventually.of_forall fun _ _ => by rw [sub_self,norm_zero,mul_zero]⟩

lemma symm (h : NearAt n g f) : NearAt n f g := by
  obtain ⟨A,a,t⟩ := h
  exact ⟨A,a,t.mono fun _ e => e.symm⟩

lemma trans (a : NearAt n g f) (b : NearAt n f h) : NearAt n g h := by
  obtain ⟨A,ha,e⟩ := a
  obtain ⟨B,hb,t⟩ := b
  refine ⟨A+B,add_nonneg ha hb,?_⟩
  filter_upwards [e,t] with x u v
  rw [mul_add];exact u.trans v

lemma weaken (a : NearAt n g f) (e : m ≤ n) : NearAt m g f := by
  obtain ⟨A,ha,t⟩ := a
  exact ⟨A,ha,t.mono fun x hx => hx.mono (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (clock x).property.1.le (clock x).property.2 e) ha)⟩

lemma congr (a : NearAt n g f) (u : ∀ᶠ x in stage, g x = h x)
    (v : ∀ᶠ x in stage, f x = l x) : NearAt n h l := by
  obtain ⟨A,ha,e⟩ := a
  refine ⟨A,ha,?_⟩
  filter_upwards [e,u,v] with x t i j
  rw [← i,← j];exact t

lemma mul (a : NearAt n g f) (b : NearAt n h l) (p : Managed d g) :
    NearAt n (fun x => g x*h x) (fun x => f x*l x) := by
  obtain ⟨A,ha,e⟩ := a
  obtain ⟨B,hb,t⟩ := b
  refine ⟨3*(A+B),by positivity,?_⟩
  filter_upwards [e,t,p.bounded 1 (by norm_num : (0:ℝ)<1/2)] with x u v w
  have ht := (pow_pos (clock x).property.1 n).le
  have h₁ := u.mono (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hb) ht)
  have h₂ := v.mono (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha) ht)
  exact (Mix.mul_close w h₁ h₂).mono (le_of_eq (by ring))

lemma inv (a : NearAt n g f) (p : Managed d g) :
    NearAt n (fun x => (g x)⁻¹) (fun x => (f x)⁻¹) := by
  obtain ⟨A,ha,e⟩ := a
  refine ⟨2*A,by positivity,?_⟩
  filter_upwards [e,p.bounded 1 (by norm_num : (0:ℝ)<1/2)] with x u w
  exact (Mix.inv_close w u).mono (le_of_eq (by ring))

end NearAt

variable {a b c u : Ω → Actual ι}

structure Mark (d : ℕ) (a : Ω → Actual ι) : Prop where
  projection : ∀ᶠ x in stage, (torus ι).ρ (Mix.pick (a x)) = a x
  ok : Managed d (Mix.pick ∘ a)

namespace Mark

lemma ofLift (p : Managed d g) (e : ∀ᶠ x in stage, (torus ι).ρ (g x) = a x) : Mark d a := by
  have he := p.selected e
  refine ⟨?_,p.congr (he.mono fun _ h => h.symm)⟩
  filter_upwards [he,e] with x i j
  rw [i,j]

lemma weaken (p : Mark d a) (e : n ≤ d) : Mark n a :=
  ⟨p.projection,p.ok.weaken e⟩

lemma one (d : ℕ) : Mark d (fun _ : Ω => (1:Actual ι)) :=
  ofLift (Managed.one _) (Eventually.of_forall fun _ => map_one _)

lemma mul_projection (p : Mark d a) (q : Mark d b) :
    ∀ᶠ x in stage, (torus ι).ρ (Mix.pick (a x) * Mix.pick (b x)) = a x * b x := by
  filter_upwards [p.projection,q.projection] with x e f
  rw [map_mul,e,f]

lemma mul (p : Mark d a) (q : Mark d b) : Mark d (fun x => a x*b x) :=
  ofLift (p.ok.mul q.ok) (p.mul_projection q)

lemma mul_eq (p : Mark d a) (q : Mark d b) :
    ∀ᶠ x in stage, Mix.pick (a x*b x) = Mix.pick (a x)*Mix.pick (b x) :=
  (p.ok.mul q.ok).selected (a:=fun x => a x*b x) (p.mul_projection q)

lemma inv_projection (p : Mark d a) :
    ∀ᶠ x in stage, (torus ι).ρ (Mix.pick (a x))⁻¹ = (a x)⁻¹ :=
  p.projection.mono fun x e => by rw [map_inv,e]

lemma inv [DecidableEq ι] (p : Mark d a) : Mark d (fun x => (a x)⁻¹) :=
  ofLift p.ok.inv p.inv_projection

lemma inv_eq [DecidableEq ι] (p : Mark d a) :
    ∀ᶠ x in stage, Mix.pick (a x)⁻¹ = (Mix.pick (a x))⁻¹ :=
  p.ok.inv.selected (a:=fun x => (a x)⁻¹) p.inv_projection

lemma cloud (p : Mark 0 a) (r : ℕ) : ∀ᶠ x in stage,
    a x ∈ Pass.cloud ι r (σ x) (env x).r₀
      (Pass.high (env x).K (env x).C (σ x) (env x).M) := by
  obtain ⟨A,_,e⟩ := p.ok.low r
  filter_upwards [p.projection,e,p.ok.high.accepted,
    pay (Ω:=Ω) (show 1 < 2*(0+1) by decide) A] with x h t w q
  exact ⟨h,t.trans (by simpa only [pow_one] using q),w⟩

end Mark

structure Joint (n : ℕ) (a b : Ω → Actual ι) : Prop where
  left : Mark 0 a
  right : Mark 0 b
  close : NearAt n (Mix.pick ∘ a) (Mix.pick ∘ b)

namespace Joint
lemma refl (n : ℕ) (h : Mark 0 a) : Joint n a a := ⟨h,h,NearAt.refl ..⟩

lemma mul (h : Joint n a b) (k : Joint n c u) :
    Joint n (fun x => a x*c x) (fun x => b x*u x) := by
  refine ⟨h.left.mul k.left,h.right.mul k.right,?_⟩
  exact (h.close.mul k.close h.left.ok).congr
    ((h.left.mul_eq k.left).mono fun _ h => h.symm)
    ((h.right.mul_eq k.right).mono fun _ h => h.symm)

lemma inv [DecidableEq ι] (h : Joint n a b) :
    Joint n (fun x => (a x)⁻¹) (fun x => (b x)⁻¹) :=
  ⟨h.left.inv,h.right.inv,(h.close.inv h.left.ok).congr
    (h.left.inv_eq.mono fun _ e => e.symm) (h.right.inv_eq.mono fun _ e => e.symm)⟩

lemma pairs (h : Joint n a b) (r : ℕ) (hm : m < 2*n) : ∀ᶠ x in stage,
    (a x,b x) ∈ Pass.pairs (Pass.cloud ι r (σ x) (env x).r₀
      (Pass.high (env x).K (env x).C (σ x) (env x).M)) (σ x^m) := by
  obtain ⟨A,_,e⟩ := h.close
  filter_upwards [h.left.cloud r,h.right.cloud r,e,pay_clock (Ω:=Ω) hm A] with x i j v w
  exact ⟨i,j,v.mono w⟩

end Joint
end HaefligerThurston.TorusCalc

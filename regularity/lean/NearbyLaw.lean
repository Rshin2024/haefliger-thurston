import NearbyPropagation
import RapidOneBall

/-! A local cocycle law near the identity yields compatible
automorphisms on the extension over rapidly converging tails. -/
noncomputable section
namespace HaefligerThurston.Nearby
open Rapid Shifts Filter Metric Set Topology Local
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {A : Type} [AddCommGroup A] {ε : ℝ}

structure Law (ε : ℝ) (c : Diff E → Diff E → A) : Prop where
  pos : 0 < ε
  left : ∀ x, c 1 x = 0
  right : ∀ x, c x 1 = 0
  localLaw : ∀ x y z, Rapid.gauge x 1 ≤ ε → Rapid.gauge y 1 ≤ ε → Rapid.gauge z 1 ≤ ε →
    c x y + c (x*y) z = c y z + c x (y*z)

variable {c : Diff E → Diff E → A} {u : ℕ → Diff E}

lemma near_one (d : Sequences u) (p : 0 < ε) :
    ∀ᶠ i in atTop, Rapid.gauge (u i) 1 ≤ ε :=
  rate_eventual (gauge_sub.mp d.1.1 1) p

lemma small_uniform (p : 0 < ε) (b : ℕ) :
    ∃ m, ∀ x ∈ (scale E).U b m, Rapid.gauge x 1 ≤ ε := by
  obtain ⟨m,h⟩ := (scale E).uniform (P:=fun x _ => Rapid.gauge x 1 ≤ ε)
    (fun _ _ hx _ => near_one (scale_iff.mp hx) p) b
  exact ⟨m,fun _ hx => h _ hx _ hx⟩

lemma Law.chart (h : Law ε c) : (scale E).Chart c where
  left := h.left
  right := h.right
  assoc b := by
    obtain ⟨m,e⟩ := small_uniform (E:=E) h.pos b
    exact ⟨m,fun x hx y hy z hz => h.localLaw x y z (e _ hx) (e _ hy) (e _ hz)⟩

def Compatible (c : Diff E → Diff E → A) (t : Diff E) :=
  ∃ f : Diff E → A, ∀ u v : ℕ → Diff E, Sequences u → Sequences v →
    ∀ᶠ i in atTop,
      c (t*u i*t⁻¹) (t*v i*t⁻¹) - c (u i) (v i) = f (u i*v i)-f (u i)-f (v i)

omit [ProperSpace E] in
lemma Compatible.one : Compatible c 1 := by
  exact ⟨fun _ => 0,fun _ _ _ _ => Eventually.of_forall (fun _ => by simp)⟩

lemma Compatible.mul (t s : Diff E) (h : Compatible c t) (k : Compatible c s) :
    Compatible c (t*s) := by
  obtain ⟨f,hf⟩ := h
  obtain ⟨g,hg⟩ := k
  refine ⟨fun x => f (s*x*s⁻¹) + g x,fun u v a b => ?_⟩
  filter_upwards [hf _ _ (a.conjugate s) (b.conjugate s),hg u v a b] with i ht hs
  have e (x : Diff E) : t*s*x*(t*s)⁻¹ = t*(s*x*s⁻¹)*t⁻¹ := by group
  rw [show s*u i*s⁻¹*(s*v i*s⁻¹)=s*(u i*v i)*s⁻¹ by group] at ht
  rw [e,e,←sub_add_sub_cancel _ (c (s*u i*s⁻¹) (s*v i*s⁻¹)),ht,hs]
  abel

lemma Law.lift_small (h : Law ε c) (t : Diff E) (e : Rapid.gauge t 1 ≤ ε) :
    Compatible c t := by
  refine ⟨fun g => c t g - c (t*g*t⁻¹) t,fun u v a b => ?_⟩
  filter_upwards [near_one a h.pos,near_one b h.pos,near_one (a.conjugate t) h.pos,
    near_one (b.conjugate t) h.pos] with i hx hy ha hb
  have p := h.localLaw _ _ _ e hx hy
  have q := h.localLaw _ _ _ ha e hy
  have r := h.localLaw _ _ _ ha hb e
  rw [inv_mul_cancel_right] at q
  rw [inv_mul_cancel_right,show t*u i*t⁻¹*(t*v i*t⁻¹) = t*(u i*v i)*t⁻¹ by group] at r
  have r₁ := eq_sub_of_add_eq r
  have r₂ : c (t*u i*t⁻¹) (t*v i) =
       c (t*u i*t⁻¹) t + c (t*u i) (v i) - c t (v i) := by rw [q];abel
  have r₃ : c (t*u i) (v i) = c (u i) (v i) + c t (u i*v i) - c t (u i) := by rw [←p];abel
  rw [r₁,r₂,r₃]
  abel

lemma Law.lift (h : Law ε c) {g : Diff E} (u : Isotopic g) : Compatible c g :=
  propagate _ Compatible.one Compatible.mul h.pos h.lift_small u

end HaefligerThurston.Nearby

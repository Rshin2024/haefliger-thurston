import FiniteDirect.Order
import FiniteDirect.PlaqueBasic
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! Bisection doubles the radius for the triangle identity. The four
small triangles suffice, with no limit of transports or ODE argument. -/
noncomputable section
namespace FiniteTransport.Plaque
open Filter
open scoped Topology ContDiff
variable {k n : ℕ} {T U : Data n k} {r : ℝ}

def mid (a b : Δ k) : Δ k :=
  ⟨midpoint ℝ a.val b.val,(convex_stdSimplex ℝ _).midpoint_mem a.property b.property⟩

lemma mid_comm (a b : Δ k) : mid a b = mid b a := Subtype.ext (midpoint_comm (R:=ℝ) a.val b.val)

lemma mid_self (a : Δ k) : mid a a = a := Subtype.ext (midpoint_self _ _)

lemma shared (a b c : Δ k) (h : dist b c < 2*r) :
    dist (mid a b) (mid a c) < r := by
  apply lt_of_le_of_lt (dist_midpoint_midpoint_le a.val b.val a.val c.val)
  rw [dist_self,zero_add]
  change dist b c / 2 < r
  linarith

lemma left {a b : Δ k} (h : dist a b < 2*r) : dist a (mid a b) < r := by
  simpa only [mid_self] using shared a a b h

lemma right {a b : Δ k} (h : dist a b < 2*r) : dist (mid a b) b < r := by
  rw [mid_comm,dist_comm]
  exact left (by rw [dist_comm];exact h)

def step (T : Data n k) : Data n k :=
  fun a b => T (mid a b) b ∘ T a (mid a b)

theorem Triangle.double (h : Triangle T r) : Triangle (step T) (2*r) := by
  intro a b c ab bc ac x
  have u : dist (mid a b) (mid b c) < r := by
    rw [mid_comm a b]
    exact shared b a c ac
  have v : dist (mid a c) (mid b c) < r := by
    rw [mid_comm a c,mid_comm b c]
    exact shared c a b ab
  have w := shared a b c bc
  have h₁ := h (mid a b) b (mid b c) (right ab) (left bc) u
  have h₂ := h (mid a b) (mid a c) (mid b c) w v u
  have h₃ := h a (mid a b) (mid a c) (left ab) w (left ac)
  have h₄ := h (mid a c) (mid b c) c v (right bc) (right ac)
  simp only [Flat,step,Function.comp_apply] at *
  rw [h₁,←h₂,h₃,h₄]

lemma Spatial.double [FiniteDirect.Regularity] (h : Spatial T r) : Spatial (step T) (2*r) :=
  fun _ _ d => (h _ _ (right d)).comp (h _ _ (left d))

lemma Triangle.same (h : Triangle T r) : Near T (step T) r := by
  intro a b d
  have e : dist a b < 2*r := by linarith [dist_nonneg (x:=a) (y:=b)]
  exact funext fun x => (h _ _ _ (left e) (right e) d x).symm

lemma Near.double (h : Near T U r) : Near (step T) (step U) (2*r) := by
  intro a b d
  unfold step
  rw [h _ _ (left d),h _ _ (right d)]

lemma Supported.step (h : Supported T) : Supported (Plaque.step T) := by
  obtain ⟨R,e⟩ := h
  exact ⟨R,by intro a b x hx; simp only [Plaque.step,Function.comp_apply,e _ _ x hx]⟩

lemma step_identity (h : ∀ a x, T a a x = x) : ∀ a x, step T a a x = x := by
  intro a x
  rw [step,mid_self,Function.comp_apply,h,h]

lemma small (a b : Δ k) : dist a b ≤ 1 := by
  change dist a.val b.val ≤ 1
  apply (dist_pi_le_iff zero_le_one).mpr
  intro i
  have hi := mem_Icc_of_mem_stdSimplex a.property i
  have hj := mem_Icc_of_mem_stdSimplex b.property i
  grind [Real.dist_eq]

lemma expands (hr : 0 < r) : ∃ m : ℕ, 1 < 2^m*r := by
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1/r) (show (1:ℝ) < 2 by norm_num)
  exact ⟨m,(div_lt_iff₀ hr).mp hm⟩

end FiniteTransport.Plaque

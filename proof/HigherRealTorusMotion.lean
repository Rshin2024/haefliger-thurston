import HigherRealTorusCalcRing

/-! Actual smooth periodic flows give oriented equivariant lifts. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Smooth Prefix.Phase Evaluation AffinePlot.Sheets
open scoped ContDiff
variable {ι J : Type} [Fintype ι] [DecidableEq ι]

open Prefix.Torus

omit [DecidableEq ι] in
lemma orient {F : Prefix.Torus.Field ι} (h : Regular F) (s : ℝ) :
    Positive (wind F s) := by
  let g := wind F (s/2)
  let u := wind F (-(s/2))
  have hg : ContDiff ℝ ∞ g := h.atTime _
  have hu : ContDiff ℝ ∞ u := h.atTime _
  have e : u ∘ g = id := by ext x; simp [u,g,h.law,h.initial]
  let det := fun x => (fderiv ℝ g x).det
  have hd : Continuous det :=
    ContinuousLinearMap.continuous_det.comp (hg.continuous_fderiv (by simp))
  have hn (x : Space ι) : det x ≠ 0 := by
    intro he
    have eq := det_product hu hg x
    change (fderiv ℝ g x).det = 0 at he
    rw [e,det_id,he,mul_zero] at eq
    exact one_ne_zero eq
  have he (x y : Space ι) (hx : det x < 0) (hy : 0 < det y) : False := by
    obtain ⟨z,hz⟩ := intermediate_value_univ x y hd
      (show (0:ℝ) ∈ Set.Icc (det x) (det y) from ⟨hx.le,hy.le⟩)
    exact hn z hz
  have twice : wind F s = g ∘ g := by
    funext x
    unfold g;rw [Function.comp_apply,h.law,add_halves]
  intro x
  rw [twice,det_product hg hg]
  change 0 < det (g x) * det x
  rcases (hn (g x)).lt_or_gt with a|a <;> rcases (hn x).lt_or_gt with b|b
  · exact mul_pos_of_neg_of_neg a b
  · exact (he _ _ a b).elim
  · exact (he _ _ b a).elim
  · exact mul_pos a b

def liftWind {F : Prefix.Torus.Field ι} (h : Regular F) (s : ℝ) : Lifts ι :=
  ⟨(h.homeo s).toEquiv,h.atTime s,h.atTime (-s),
    fun v => h.shift v.val (h.per v) s,orient h s⟩

lemma vector_per (X : Vec ι J) (h : ∀ i, IsPer (X i)) (p : Data ι J) :
    Regular (vector ((atData p).hom ∘ X)) := by
  refine ⟨vector_smooth _,?_⟩
  intro v x
  ext i
  rw [vector_value,vector_value]
  exact h i p v x

def realize (D : ℕ) (X : Vec ι J) (h : ∀ i, IsPer (X i)) (p : Data ι J) : Lifts ι :=
  liftWind (vector_per X h p) (p.t.val^D)

structure Motion (ι J : Type) [Fintype ι] [DecidableEq ι] (D : ℕ) where
  pos : 0 < D
  X : Vec ι J
  per : ∀ i, IsPer (X i)

namespace Motion
variable {D : ℕ} (Φ : Motion ι J D)

def path (p : Data ι J) : Evaluation.Flow (p.t.val^D) ((atData p).hom ∘ Φ.X) where
  map := (vector_per Φ.X Φ.per p).signedFlow (p.t.val^D) |>.map
  regular := ((vector_per Φ.X Φ.per p).signedFlow (p.t.val^D)).regular
  start := ((vector_per Φ.X Φ.per p).signedFlow (p.t.val^D)).start
  velocity s x := by
    have h := ((vector_per Φ.X Φ.per p).signedFlow (p.t.val^D)).velocity s x
    rw [Regular.coords_vector] at h
    exact h

def out (p : Data ι J) : Lifts ι := realize D Φ.X Φ.per p

lemma action_out (p : Data ι J) : action (Φ.out p) = (Φ.path p).map 1 := by
  change _ = wind _ (1*(p.t.val^D))
  rw [one_mul];rfl

end Motion
end HaefligerThurston.TorusCalc

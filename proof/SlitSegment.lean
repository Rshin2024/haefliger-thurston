import SlitAffine

/-!
# Parameter-dependent straight segments between two smooth observations
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Medium
open Rapid Filter Real Set AffinePlot
open scoped ContDiff

variable {I E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [Group H] {a : Weight I} {n : ℕ} (X : Medium a E)

abbrev Instant := ↥(Icc (0:ℝ) 1)

def segmentPoint (s : Instant) : Point 1 := by
  refine ⟨![1-s.val,s.val],?_,?_⟩
  · intro i
    fin_cases i
    · exact sub_nonneg.mpr s.property.2
    exact s.property.1
  rw [Fin.sum_univ_two]
  exact sub_add_cancel .. 

def segment (x y : X.val) (s : I → Instant) :=
  X.blend ![x,y] (segmentPoint ∘ s)

lemma segment_start (x y : X.val) (s : I → Instant) (h : ∀ i, (s i).val = 0) :
    X.segment x y s = x := by
  have e : segmentPoint ∘ s = cornerAt I (0:Fin 2) := by
    funext i
    apply Subtype.ext
    change ![1-(s i).val,(s i).val] = Pi.single (0:Fin 2) 1
    rw [h]
    funext j
    fin_cases j <;> simp
  rw [segment,e,blend_corner]
  rfl

lemma segment_end (x y : X.val) (s : I → Instant) (h : ∀ i, (s i).val = 1) :
    X.segment x y s = y := by
  have e : segmentPoint ∘ s = cornerAt I (1:Fin 2) := by
    funext i
    apply Subtype.ext
    change ![1-(s i).val,(s i).val] = Pi.single (1:Fin 2) 1
    rw [h]
    funext j
    fin_cases j <;> simp
  rw [segment,e,blend_corner]
  rfl

lemma segment_right (x y g : X.val) (s : I → Instant) :
    X.segment (x*g) (y*g) s = X.segment x y s * g := by
  rw [segment,segment,← blend_right]
  apply congrArg (fun v => X.blend v _)
  funext j
  fin_cases j <;> rfl

lemma segment_respects {φ : X.val →* H} (h : X.Respects φ)
    {x y z t : X.val} (hx : φ x = φ z) (hy : φ y = φ t) (s : I → Instant) :
    φ (X.segment x y s) = φ (X.segment z t s) := by
  apply h ![x,y] ![z,t] (segmentPoint ∘ s)
  intro j
  fin_cases j
  · exact hx
  exact hy

lemma segment_formula (x y : X.val) (s : I → Instant) :
    Describes (X.segment x y s).val
      (fun i z => (1-(s i).val) • raw x.val i z + (s i).val • raw y.val i z) := by
  apply (average_spec (fun j => (![x,y] j).val) (segmentPoint ∘ s)).congr
  refine Eventually.of_forall (fun i z => ?_)
  rw [formula,mix_apply,Fin.sum_univ_two]
  rfl

lemma smooth_segment {f g : Choice I n → X.val}
    (hf : SmoothFamily (fun t => (f t).val)) (hg : SmoothFamily (fun t => (g t).val))
    (s : Point n → Instant) {r : Param n → ℝ}
    (hr : ContDiff ℝ ∞ r) (e : ∀ t, (s t).val = r t.val) :
    SmoothFamily (fun t => (X.segment (f t) (g t) (s ∘ t)).val) := by
  obtain ⟨w,d,hd⟩ := hf
  obtain ⟨v,c,hc⟩ := hg
  have hr₀ : ContDiff ℝ ∞ (fun t => 1-r t) := contDiff_const.sub hr
  have h₀ := (hd.relax (w.left v)).1.smul hr₀
  have h₁ := (hc.relax (w.right v)).1.smul hr
  refine ⟨w.meet v,_,h₀.add h₁,?_⟩
  intro t
  apply (X.segment_formula _ _ _).congr
  filter_upwards [hd.2 t,hc.2 t] with i hi hj
  intro z
  change (1-(s (t i)).val) • raw (f t).val i z + (s (t i)).val • raw (g t).val i z =
    z + ((1-r (t i).val) • d i (t i) z + r (t i).val • c i (t i) z)
  rw [e,hi,hj]
  module

end HaefligerThurston.ThinArray.Slit.Medium

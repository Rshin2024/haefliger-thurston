import SlitPeriodic

/-!
# Jointly smooth families of observations

A single displacement on each simplex has a rapid joint extension.
All selectors observe its true values. This condition supplies a
cofinite common representative, with global smooth inverse on the
product, and is stable under constant right translation.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Filter Set Real AffinePlot
open scoped ContDiff

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : Weight I} {w : Witness a} {m n : ℕ}

def Witnessed (w : Witness a) (f : Choice I n → ambient a E) (d : I → Point n → E → E) :=
  Extension w d ∧ ∀ t : Choice I n, Describes (f t) (fun i z => z + d i (t i) z)

def SmoothFamily (f : Choice I n → ambient a E) :=
  ∃ w : Witness a, ∃ d : I → Point n → E → E, Witnessed w f d

variable {f : Choice I n → ambient a E} {d : I → Point n → E → E}

lemma Witnessed.relax {v : Witness a} (h : Witnessed w f d) (he : v.val ≤ w.val) :
    Witnessed v f d := ⟨h.1.relax he,h.2⟩

lemma Witnessed.uniform {v : Witness a} {c : I → Point n → E → E}
    (h : Witnessed w f d) (k : Witnessed v f c) :
    ∀ᶠ i in cofinite, ∀ t, d i t = c i t := by
  have : Nonempty (Point n) := ⟨last n⟩
  apply all_parameters.mp
  intro t
  filter_upwards [h.2 t,k.2 t] with i hi hj
  exact funext fun z => add_left_cancel ((hi z).symm.trans (hj z))

lemma Witnessed.right {x : I → Equiv.Perm E} (h : Witnessed w f d) (hx : Fast w x) :
    Witnessed w (fun t => f t * hx.classOf)
      (fun i t z => d i t (x i z) + drift x i z) := by
  obtain ⟨u,hu,he⟩ := h.1
  have hd := hx.1.pre (ContinuousLinearMap.snd ℝ (Param n) E)
  have hm := hu.compose (hd.post (ContinuousLinearMap.inr ℝ (Param n) E))
  refine ⟨⟨_,hm.add hd,?_⟩,?_⟩
  · filter_upwards [he] with i hi
    intro t z
    have e : ((ContinuousLinearMap.inr ℝ (Param n) E ∘
        (drift x i ∘ ContinuousLinearMap.snd ℝ (Param n) E)) + (id:Param n × E → Param n × E)) (t.val,z) =
        (t.val,x i z) := by
      change ((0:Param n),x i z-z) + (t.val,z) = _
      simp
    rw [Pi.add_apply,Function.comp_apply,e,hi]
    rfl
  intro t
  apply ((h.2 t).mul (Describes.ofFast hx)).congr
  refine Eventually.of_forall (fun i z => ?_)
  change x i z + d i (t i) (x i z) = z + (d i (t i) (x i z) + (x i z-z))
  rw [add_comm (d i (t i) _),← add_assoc z,add_sub_cancel]

lemma SmoothFamily.constant (g : ambient a E) : SmoothFamily (fun _ : Choice I n => g) := by
  obtain ⟨w,h⟩ := raw_fast g
  refine ⟨w,fun i _ => drift (raw g) i,constant_field h.1,?_⟩
  intro t
  apply (describes g).congr
  exact Eventually.of_forall fun _ _ => (add_sub_cancel ..).symm

lemma SmoothFamily.right (h : SmoothFamily f) (g : ambient a E) :
    SmoothFamily (fun t => f t * g) := by
  obtain ⟨w,d,hd⟩ := h
  obtain ⟨v,x,hx,rfl⟩ := ambient_out g
  exact ⟨w.meet v,_,(hd.relax (w.left v)).right (hx.relax (w.right v))⟩

lemma SmoothFamily.pull (h : SmoothFamily f) (v : Fin (m+1) → Point n) :
    SmoothFamily (fun t => f (pullChoice v t)) := by
  obtain ⟨w,d,hd⟩ := h
  exact ⟨w,_,hd.1.pull v,fun t => hd.2 (pullChoice v t)⟩

variable [CompleteSpace E]

lemma SmoothFamily.affine (x : Fin (n+1) → ambient a E) :
    SmoothFamily (average x) := by
  obtain ⟨w,hw⟩ := formula_extension x
  refine ⟨w,_,hw,?_⟩
  intro t
  apply (average_spec x t).congr
  exact Eventually.of_forall fun _ _ => (add_sub_cancel ..).symm

theorem SmoothFamily.global (h : SmoothFamily f) :
    ∃ (w : Witness a) (x : I → Equiv.Perm (Param n × E)), Fast w x ∧
      (∀ᶠ i in cofinite, ∀ t z, (x i (t,z)).1 = t) ∧
      ∀ t : Choice I n, Describes (f t) (fun i z => (x i ((t i).val,z)).2) := by
  obtain ⟨w,d,⟨u,hu,he⟩,hd⟩ := h
  obtain ⟨x,hx,hg⟩ := Analysis.joint hu
  refine ⟨w,x,hx,hg.mono (fun _ hi t z => congrArg Prod.fst (hi t z)),?_⟩
  intro t
  apply (hd t).congr
  filter_upwards [he,hg] with i hi hj
  intro z
  rw [hj,hi]

end HaefligerThurston.ThinArray.Slit

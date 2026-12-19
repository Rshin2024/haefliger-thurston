import FiniteSlotShrink

/-!
# Individual unmarked smooth families

The displacement and inverse displacement have bounded joint derivatives
in every order, including the value. No smallness or compact support is
imposed. The singleton field notation reuses the uniform chain estimates.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Rapid Filter Set Real AffinePlot
open scoped ContDiff

variable {E X Y T S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup S] [NormedSpace ℝ S]

def singletonWeight : ThinArray.Weight Unit :=
  ⟨fun _ => 1,fun _ => zero_lt_one,fun _ => Set.toFinite _⟩

def single : ThinArray.Witness singletonWeight where
  val _ := 0
  nonneg _ := le_rfl
  faster _ _ := eventually_cofinite.mpr (Set.toFinite _)

def Bounded (u : X → Y) := ThinArray.Field single (fun _ => u)

namespace Bounded

variable {u v : X → Y} {f : X → X}

theorem of_size (h : ContDiff ℝ ∞ u) (k : ∀ n, ∃ b, Size u n b) : Bounded u := by
  refine ⟨fun _ => h,?_⟩
  intro n
  obtain ⟨b,hb⟩ := k n
  refine ⟨fun _ => b,?_,fun _ => hb⟩
  intro M _
  exact ⟨b,(hb 0).nonneg,fun i => by simp [single]⟩

lemma smooth (h : Bounded u) : ContDiff ℝ ∞ u := ThinArray.Field.smooth h ()

lemma size (h : Bounded u) (n : ℕ) : ∃ b, Size u n b := by
  obtain ⟨b,_,hb⟩ := ThinArray.Field.norm h n
  exact ⟨b (),hb ()⟩

lemma compact [FiniteDimensional ℝ X] (h : ContDiff ℝ ∞ u) (k : HasCompactSupport u) :
    Bounded u := by
  apply of_size h
  intro n
  obtain ⟨b,_,hb⟩ := ThinArray.compact_size h k n
  exact ⟨b,hb⟩

lemma add (h : Bounded u) (k : Bounded v) : Bounded (u+v) := ThinArray.Field.add h k

lemma pre (h : Bounded u) (L : T →L[ℝ] X) : Bounded (u ∘ L) := ThinArray.Field.pre h L

lemma post (h : Bounded u) (L : Y →L[ℝ] T) : Bounded (L ∘ u) := ThinArray.Field.post h L

lemma compose (h : Bounded u) (k : Bounded f) : Bounded (u ∘ (f+id)) :=
  ThinArray.Field.compose h k

lemma translate (h : Bounded u) (x : X) : Bounded (fun y => u (x+y)) :=
  ThinArray.Field.translate h (fun _ => x)

lemma zero : Bounded (0 : X → Y) := ThinArray.Field.zero _

end Bounded

def shift (f : T → Equiv.Perm E) (p : T × E) := f p.1 p.2 - p.2

structure Global (f : T → Equiv.Perm E) : Prop where
  forward : Bounded (shift f)
  inverse : Bounded (shift f⁻¹)

namespace Global

variable {f g : T → Equiv.Perm E}

lemma smooth (h : Global f) : ContDiff ℝ ∞ (fun p : T × E => f p.1 p.2) := by
  have e : (fun p : T × E => f p.1 p.2) = shift f + Prod.snd :=
    funext fun _ => (sub_add_cancel _ _).symm
  rw [e]
  exact h.forward.smooth.add contDiff_snd

lemma inv (h : Global f) : Global f⁻¹ := ⟨h.inverse,by rw [inv_inv];exact h.forward⟩

lemma smooth_inv (h : Global f) : ContDiff ℝ ∞ (fun p : T × E => (f p.1).symm p.2) :=
  h.inv.smooth

lemma mul_forward (h : Bounded (shift f)) (k : Bounded (shift g)) : Bounded (shift (f*g)) := by
  let L := ContinuousLinearMap.inr ℝ T E
  have e : shift (f*g) = shift f ∘ ((L ∘ shift g) + id) + shift g := by
    funext z
    have he : ((L ∘ shift g) + (id : T × E → T × E)) z = (z.1,g z.1 z.2) := by
      change ((0:T),g z.1 z.2-z.2) + z = _
      exact Prod.ext (zero_add _) (sub_add_cancel _ _)
    rw [Pi.add_apply,Function.comp_apply,he]
    change f z.1 (g z.1 z.2) - z.2 = f z.1 (g z.1 z.2) - g z.1 z.2 + (g z.1 z.2-z.2)
    abel
  rw [e]
  exact (h.compose (k.post L)).add k

lemma mul (h : Global f) (k : Global g) : Global (f*g) :=
  ⟨mul_forward h.forward k.forward,by rw [mul_inv_rev]; exact mul_forward k.inverse h.inverse⟩

lemma pre (h : Global f) (L : S →L[ℝ] T) : Global (f ∘ L) :=
  ⟨h.forward.pre (L.prodMap (ContinuousLinearMap.id ℝ E)),
    h.inverse.pre (L.prodMap (ContinuousLinearMap.id ℝ E))⟩

lemma atTime (h : Global f) (t : T) : Global (fun _ : S => f t) := by
  let L := ContinuousLinearMap.snd ℝ S E
  have hs {u : T → Equiv.Perm E} (k : Bounded (shift u)) :
      Bounded (shift (fun _ : S => u t)) := by
    have e := ((k.translate (t,(0:E))).pre (ContinuousLinearMap.inr ℝ T E)).pre L
    simpa only [Function.comp_def,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add]
      using! e
  exact ⟨hs h.forward,hs h.inverse⟩

lemma one : Global (1 : T → Equiv.Perm E) := by
  have e : shift (1:T → Equiv.Perm E) = 0 := funext fun _ => sub_self _
  exact ⟨by rw [e];exact Bounded.zero,by rw [inv_one,e];exact Bounded.zero⟩

end Global
end HaefligerThurston.FiniteSlot

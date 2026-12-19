import SlitPatch

/-!
# Actual translations of the marked germs and their homology
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Translation
open Rapid Filter Metric Set ThinArray.Internal Tail Tail.Bar

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Weight I}
  {w : Witness a} {x : I → Equiv.Perm E} (c : I → E)

def move (x : I → Equiv.Perm E) (i : I) : Equiv.Perm E := slide (c i) * x i * (slide (c i))⁻¹

omit [NormedSpace ℝ E] in
lemma apply (x : I → Equiv.Perm E) (i : I) (z : E) : move c x i z = x i (z-c i) + c i := rfl

lemma field (h : Field w (drift x)) : Field w (drift (move c x)) := by
  have e : drift (move c x) = fun i z => drift x i (-c i + z) := by
    funext i z
    rw [drift,apply,drift,add_comm (-c i),← sub_eq_add_neg]
    abel
  rw [e]
  exact h.translate _

lemma fast (h : Fast w x) : Fast w (move c x) := by
  have e : (move c x)⁻¹ = move c x⁻¹ := by
    funext i
    rw [Pi.inv_apply,move,move,Pi.inv_apply,mul_inv_rev,mul_inv_rev,inv_inv,← mul_assoc]
  exact ⟨field c h.1,e.symm ▸ field c h.2⟩

def rawHom :
    Germ (cofinite : Filter I) (Equiv.Perm E) →* Germ (cofinite : Filter I) (Equiv.Perm E) :=
  (MulAut.conj (germ (fun i => slide (c i)))).toMonoidHom

omit [NormedSpace ℝ E] in
lemma raw_apply (x : I → Equiv.Perm E) : rawHom c (germ x) = germ (move c x) := rfl

def action (a : Weight I) : ambient a E →* ambient a E :=
  ((rawHom c).comp (ambient a E).subtype).codRestrict _ (fun u => by
    obtain ⟨w,x,h,rfl⟩ := ambient_out u
    exact (fast c h).classOf.property)

lemma action_apply (h : Fast w x) : action c a h.classOf = (fast c h).classOf := rfl

lemma inverse (u : ambient a E) : action (-c) a (action c a u) = u := by
  obtain ⟨w,x,h,rfl⟩ := ambient_out u
  rw [action_apply,action_apply,class_eq]
  exact Eventually.of_forall fun _ => Equiv.ext fun _ => by
    rw [apply,apply,Pi.neg_apply,sub_neg_eq_add,add_sub_cancel_right,add_neg_cancel_right]

def equiv (a : Weight I) : ambient a E ≃* ambient a E where
  toFun := action c a
  invFun := action (-c) a
  left_inv := inverse c
  right_inv u := by simpa only [neg_neg] using inverse (-c) u
  map_mul' := map_mul _

lemma forward {U : Patch a E} {g : ambient a E} (h : g ∈ U.mark) : equiv c a g ∈ (U.shift c).mark := by
  obtain ⟨w,x,hx,⟨R,hr,hR⟩,rfl⟩ := Region.out h
  change (fast c hx).classOf ∈ _
  refine ⟨w,_,fast c hx,⟨R,hr,?_⟩,rfl⟩
  filter_upwards [hR] with i hi
  intro z hz
  rw [apply,hi _ hz,sub_add_cancel]

lemma backward {U : Patch a E} {g : ambient a E} (h : g ∈ (U.shift c).mark) :
    (equiv c a).symm g ∈ U.mark := by
  obtain ⟨w,x,hx,⟨R,hr,hR⟩,rfl⟩ := Region.out h
  change (fast (-c) hx).classOf ∈ _
  refine ⟨w,_,fast (-c) hx,⟨R,hr,?_⟩,rfl⟩
  filter_upwards [hR] with i hi
  intro z hz
  rw [apply,hi,sub_add_cancel]
  change z - (-c) i - c i ∉ U.area.zone w R i
  rwa [Pi.neg_apply,sub_neg_eq_add,add_sub_cancel_right]

def onMark (U : Patch a E) : U.mark ≃* (U.shift c).mark :=
  restrictEquiv (equiv c a) _ _ (fun _ h => forward c h) (fun _ h => backward c h)

lemma resolve {U V : Patch a E} {p : ℕ} (h : Resolution U.mark V.mark p) :
    Resolution (U.shift c).mark (V.shift c).mark p := by
  have e : (U.shift c).mark ≤ (V.shift c).mark := by
    intro z hz
    have he := forward c (U:=V) (h.le (backward c hz))
    rwa [MulEquiv.apply_symm_apply] at he
  refine ⟨e,transfer_vanishing (onMark c V) h.lower,?_⟩
  exact transfer_square (onMark c U) (onMark c V) (MonoidHom.ext (fun _ => Subtype.ext rfl))
    h.compare

end HaefligerThurston.ThinArray.Slit.Translation

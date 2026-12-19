import ThinArrayFields
import ThinArrayTail

/-!
# The unmarked group of rapidly converging smooth maps at infinity

Neither the displacement nor the inverse displacement has a compact
support condition here. Their global fixed-order derivatives, including
order zero, are controlled at a common faster witness.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter
open scoped ContDiff

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Weight I}
  {w v : Witness a} {x y : I → Equiv.Perm E}

def drift (x : I → Equiv.Perm E) := fun i z => x i z - z

omit [NormedSpace ℝ E] in
lemma drift_plus (x : I → Equiv.Perm E) (i : I) : drift x i + id = ⇑(x i) := by
  funext p
  rw [Pi.add_apply,drift,id_eq,sub_add_cancel]

omit [NormedSpace ℝ E] in
lemma drift_mul (x y : I → Equiv.Perm E) :
    drift (x*y) = fun i => (drift x i ∘ (drift y i + id)) + drift y i := by
  funext i p
  rw [drift_plus,Pi.add_apply,Function.comp_apply,drift,drift,drift,Pi.mul_apply,
    Equiv.Perm.mul_apply]
  abel

def Fast (w : Witness a) (x : I → Equiv.Perm E) := Field w (drift x) ∧ Field w (drift x⁻¹)

lemma Fast.one (w : Witness a) : Fast w (1 : I → Equiv.Perm E) := by
  have h : Field w (drift (1 : I → Equiv.Perm E)) := by
    have e (i) : drift (1:I → Equiv.Perm E) i = (0:E → E) := funext fun _ => sub_self _
    exact ⟨fun i => by rw [e]; exact contDiff_const,fun n =>
      ⟨0,zero_rate _,fun _ => Size.one n⟩⟩
  exact ⟨h,by rw [inv_one]; exact h⟩

lemma Fast.relax (h : Fast w x) (e : v.val ≤ w.val) : Fast v x :=
  ⟨h.1.relax e,h.2.relax e⟩

lemma fast_product (h : Field w (drift x)) (k : Field w (drift y)) :
    Field w (drift (x*y)) := by
  rw [drift_mul]
  exact (h.compose k).add k

lemma Fast.mul (h : Fast w x) (k : Fast w y) : Fast w (x*y) :=
  ⟨fast_product h.1 k.1,by rw [mul_inv_rev]; exact fast_product k.2 h.2⟩

lemma Fast.inv (h : Fast w x) : Fast w x⁻¹ :=
  ⟨h.2,by rw [inv_inv]; exact h.1⟩

lemma Fast.smooth (h : Fast w x) (i : I) : ContDiff ℝ ∞ (fun p => x i p) := by
  have e : ContDiff ℝ ∞ (drift x i + id) := (h.1.smooth i).add contDiff_id
  rwa [drift_plus] at e

lemma Fast.near (h : Fast w x) : ∀ᶠ i in cofinite, ∀ p, dist (x i p) p ≤ Real.exp (-w.val i) := by
  filter_upwards [h.1.displacement] with i hi
  intro p
  rw [dist_eq_norm]
  exact hi p

def ambientArrays (a : Weight I) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Subgroup (I → Equiv.Perm E) where
  carrier := {x | ∃ w : Witness a, Fast w x}
  one_mem' := ⟨a.initial,Fast.one _⟩
  mul_mem' := by
    rintro x y ⟨u,h⟩ ⟨v,k⟩
    exact ⟨u.meet v,(h.relax (u.left v)).mul (k.relax (u.right v))⟩
  inv_mem' := by
    rintro x ⟨u,h⟩
    exact ⟨u,h.inv⟩

def ambient (a : Weight I) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (ambientArrays a E).map germ

def Fast.classOf (h : Fast w x) : ambient a E :=
  ⟨germ x,Subgroup.mem_map.mpr ⟨x,⟨w,h⟩,rfl⟩⟩

lemma class_eq (h : Fast w x) (k : Fast v y) :
    h.classOf = k.classOf ↔ x =ᶠ[cofinite] y := by
  rw [← Subtype.val_inj]
  exact germ_eq

lemma ambient_out (g : ambient a E) :
    ∃ (w : Witness a) (x : I → Equiv.Perm E) (h : Fast w x), g = h.classOf := by
  obtain ⟨x,⟨w,h⟩,he⟩ := Subgroup.mem_map.mp g.property
  exact ⟨w,x,h,Subtype.ext he.symm⟩

lemma Fast.class_mul (h : Fast w x) (k : Fast w y) : (h.mul k).classOf = h.classOf * k.classOf :=
  Subtype.ext (map_mul germ _ _)

lemma Fast.class_inv (h : Fast w x) : h.inv.classOf = h.classOf⁻¹ :=
  Subtype.ext (map_inv germ _)

lemma Fast.class_relax (h : Fast w x) (e : v.val ≤ w.val) :
    (h.relax e).classOf = h.classOf := Subtype.ext rfl

def underlying (I E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (I → Diff E) →* (I → Equiv.Perm E) where
  toFun u := fun i => (u i).val
  map_one' := rfl
  map_mul' _ _ := rfl

lemma underlying_fast {u : I → Diff E} (h : Both w.val u) : Fast w (underlying I E u) :=
  ⟨⟨fun i => smooth_move (u i),h.1⟩,⟨fun i => smooth_move (u i)⁻¹,h.2⟩⟩

end HaefligerThurston.ThinArray

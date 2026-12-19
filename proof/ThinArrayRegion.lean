import ThinArrayAmbient

/-!
# Normal support marks in the unmarked array group

A mark is an increasing family of regions parameterized by a witness
and a radius. Passing to a slower witness and enlarging the radius
can only enlarge the region. Thickening by a single rapid displacement
is allowed. This last property proves normality on tails.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Filter Set Real Metric

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Weight I}

structure Region (a : Weight I) (E : Type) [NormedAddCommGroup E] where
  zone : Witness a → ℝ → I → Set E
  grow : ∀ {w v : Witness a}, v.val ≤ w.val → ∀ {R S : ℝ}, 0 ≤ R → R ≤ S →
    ∀ i, zone w R i ⊆ zone v S i
  slack : ∀ w R, 0 ≤ R → ∃ S : ℝ, 0 ≤ S ∧
    ∀ᶠ i in cofinite, ∀ p ∈ zone w R i, ∀ q, dist q p ≤ exp (-w.val i) → q ∈ zone w S i

namespace Region

variable {U V : Region a E} {w v : Witness a} {x y : I → Equiv.Perm E}

def Fits (U : Region a E) (w : Witness a) (x : I → Equiv.Perm E) :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ i in cofinite, ∀ p ∉ U.zone w R i, x i p = p

omit [NormedSpace ℝ E] in
lemma Fits.relax (h : U.Fits w x) (e : v.val ≤ w.val) : U.Fits v x := by
  obtain ⟨R,hr,hR⟩ := h
  refine ⟨R,hr,?_⟩
  filter_upwards [hR] with i hi
  exact fun p hp => hi p (fun he => hp (U.grow e hr le_rfl i he))

omit [NormedSpace ℝ E] in
lemma Fits.congr (h : U.Fits w x) (e : x =ᶠ[cofinite] y) : U.Fits w y := by
  obtain ⟨R,hr,hR⟩ := h
  refine ⟨R,hr,?_⟩
  filter_upwards [hR,e] with i hi he
  rw [← he]
  exact hi

omit [NormedSpace ℝ E] in
lemma Fits.inv (h : U.Fits w x) : U.Fits w x⁻¹ := by
  obtain ⟨R,hr,hR⟩ := h
  refine ⟨R,hr,?_⟩
  filter_upwards [hR] with i hi
  exact fun p hp => (x i).symm_apply_eq.mpr (hi p hp).symm

omit [NormedSpace ℝ E] in
lemma Fits.mul (h : U.Fits w x) (k : U.Fits w y) : U.Fits w (x*y) := by
  obtain ⟨R,hr,hR⟩ := h
  obtain ⟨S,hs,hS⟩ := k
  refine ⟨max R S,hr.trans (le_max_left ..),?_⟩
  filter_upwards [hR,hS] with i hi hj
  intro p hp
  rw [Pi.mul_apply,Equiv.Perm.mul_apply,hj p (fun e => hp (U.grow le_rfl hs (le_max_right ..) i e)),
    hi p (fun e => hp (U.grow le_rfl hr (le_max_left ..) i e))]

lemma Fits.conj (h : U.Fits w x) (g : Fast w y) : U.Fits w (y*x*y⁻¹) := by
  obtain ⟨R,hr,hR⟩ := h
  obtain ⟨S,hs,hS⟩ := U.slack w R hr
  refine ⟨S,hs,?_⟩
  filter_upwards [hR,hS,g.near] with i hi hj hy
  intro p hp
  have ho : (y i)⁻¹ p ∉ U.zone w R i := by
    intro he
    have h₁ := hj _ he _ (hy ((y i)⁻¹ p))
    exact hp ((y i).apply_symm_apply p ▸ h₁)
  simp only [Pi.mul_apply,Equiv.Perm.mul_apply,Pi.inv_apply,hi _ ho]
  exact (y i).apply_symm_apply _

def mark (U : Region a E) : Subgroup (ambient a E) where
  carrier := {g | ∃ (w : Witness a) (x : I → Equiv.Perm E) (h : Fast w x),
    U.Fits w x ∧ g = h.classOf}
  one_mem' := ⟨a.initial,1,Fast.one _,⟨0,le_rfl,Eventually.of_forall (fun _ _ _ => rfl)⟩,
    Subtype.ext (map_one germ).symm⟩
  mul_mem' := by
    rintro _ _ ⟨w,x,h,k,rfl⟩ ⟨v,y,g,l,rfl⟩
    exact ⟨w.meet v,x*y,(h.relax (w.left v)).mul (g.relax (w.right v)),
      (k.relax (w.left v)).mul (l.relax (w.right v)),Subtype.ext (map_mul germ _ _).symm⟩
  inv_mem' := by
    rintro _ ⟨w,x,h,k,rfl⟩
    exact ⟨w,x⁻¹,h.inv,k.inv,h.class_inv.symm⟩

lemma mem (h : Fast w x) : h.classOf ∈ U.mark ↔ ∃ v : Witness a, U.Fits v x := by
  constructor
  · rintro ⟨v,y,k,u,e⟩
    exact ⟨v,u.congr (class_eq k h |>.mp e.symm)⟩
  · rintro ⟨v,u⟩
    exact ⟨w.meet v,x,h.relax (w.left v),u.relax (w.right v),Subtype.ext rfl⟩

lemma out {g : ambient a E} (h : g ∈ U.mark) :
    ∃ (w : Witness a) (x : I → Equiv.Perm E) (k : Fast w x), U.Fits w x ∧ g = k.classOf := h

instance mark_normal (U : Region a E) : U.mark.Normal where
  conj_mem := by
    intro g hg f
    obtain ⟨w,x,h,k,rfl⟩ := out hg
    obtain ⟨v,y,l,rfl⟩ := ambient_out f
    have h₁ := h.relax (w.left v)
    have h₂ := l.relax (w.right v)
    refine ⟨w.meet v,y*x*y⁻¹,(h₂.mul h₁).mul h₂.inv,(k.relax (w.left v)).conj h₂,?_⟩
    apply Subtype.ext
    change germ y * germ x * (germ y)⁻¹ = germ (y*x*y⁻¹)
    rw [map_mul,map_mul,map_inv]

end Region
end HaefligerThurston.ThinArray

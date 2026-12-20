import ThinArrayRestriction

/-!
# Smooth rapid backgrounds periodic on seam collars

A seam pair specifies a center and a translation. The displacement
is periodic under that translation on a common open neighborhood of
all the chosen centers. Products and inverses shrink the radius, and
discard one finite set of slots independent of centers and points.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Filter Set Metric Real

variable {I E : Type} [NormedAddCommGroup E] {a : Weight I} {w : Witness a}
  {C : I → Set (E × E)} {x y : I → Equiv.Perm E}

def Paired (C : I → Set (E × E)) (x : I → Equiv.Perm E) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in cofinite,
    ∀ p v, (p,v) ∈ C i → ∀ z, dist z p < ε → x i (z+v) = x i z + v

lemma Paired.one (C : I → Set (E × E)) : Paired C (1:I → Equiv.Perm E) :=
  ⟨1,zero_lt_one,Eventually.of_forall (fun _ _ _ _ _ _ => rfl)⟩

lemma Paired.congr (h : Paired C x) (e : x =ᶠ[cofinite] y) : Paired C y := by
  obtain ⟨ε,he,hx⟩ := h
  refine ⟨ε,he,?_⟩
  filter_upwards [hx,e] with i hi hj
  rw [← hj]
  exact hi

variable [NormedSpace ℝ E]

lemma Paired.mul (hx : Paired C x) (hy : Paired C y) (h : Fast w y) : Paired C (x*y) := by
  obtain ⟨ε,he,hx⟩ := hx
  obtain ⟨δ,hd,hy⟩ := hy
  refine ⟨min δ (ε/2),lt_min hd (by positivity),?_⟩
  filter_upwards [hx,hy,h.near,witness_small w (show 0 < ε/2 by positivity)] with i hi hj hu hv
  intro p v hp z hz
  have hs : dist (y i z) p < ε := by
    linarith [dist_triangle (y i z) z p,hu z,(lt_min_iff.mp hz).2]
  rw [Pi.mul_apply,Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,hj _ _ hp z (lt_min_iff.mp hz).1,
    hi _ _ hp _ hs]

lemma Paired.inv (hx : Paired C x) (h : Fast w x) : Paired C x⁻¹ := by
  obtain ⟨ε,he,hx⟩ := hx
  refine ⟨ε/2,by positivity,?_⟩
  filter_upwards [hx,h.inv.near,witness_small w (show 0 < ε/2 by positivity)] with i hi hu hv
  intro p v hp z hz
  have hs : dist (x⁻¹ i z) p < ε := by
    linarith [dist_triangle (x⁻¹ i z) z p,hu z]
  apply (x i).injective
  rw [hi _ _ hp _ hs]
  exact ((x i).apply_symm_apply _).trans
    (congrArg (· + v) ((x i).apply_symm_apply z).symm)

def periodic (a : Weight I) (C : I → Set (E × E)) : Subgroup (ambient a E) where
  carrier := {g | ∃ (w : Witness a) (x : I → Equiv.Perm E) (h : Fast w x),
    Paired C x ∧ g = h.classOf}
  one_mem' := ⟨a.initial,1,Fast.one _,Paired.one _,Subtype.ext (map_one germ).symm⟩
  mul_mem' := by
    rintro _ _ ⟨w,x,hx,u,rfl⟩ ⟨v,y,hy,t,rfl⟩
    exact ⟨w.meet v,x*y,(hx.relax (w.left v)).mul (hy.relax (w.right v)),u.mul t hy,
      Subtype.ext (map_mul germ _ _).symm⟩
  inv_mem' := by
    rintro _ ⟨w,x,hx,u,rfl⟩
    exact ⟨w,x⁻¹,hx.inv,u.inv hx,hx.class_inv.symm⟩

lemma periodic_iff (h : Fast w x) : h.classOf ∈ periodic a C ↔ Paired C x := by
  constructor
  · rintro ⟨v,y,k,t,e⟩
    exact t.congr ((class_eq k h).mp e.symm)
  · exact fun he => ⟨w,x,h,he,rfl⟩

def Clear (U : Region a E) (C : I → Set (E × E)) :=
  ∀ w R, 0 ≤ R → ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in cofinite, ∀ p v, (p,v) ∈ C i →
    ∀ z, dist z p < ε → z ∉ U.zone w R i ∧ z+v ∉ U.zone w R i

lemma Clear.mark_le {U : Region a E} (h : Clear U C) : U.mark ≤ periodic a C := by
  intro g hg
  obtain ⟨w,x,hx,⟨R,hr,hR⟩,rfl⟩ := Region.out hg
  obtain ⟨ε,he,hu⟩ := h w R hr
  apply (periodic_iff hx).mpr
  refine ⟨ε,he,?_⟩
  filter_upwards [hu,hR] with i hi hj
  intro p v hp z hz
  obtain ⟨a,b⟩ := hi p v hp z hz
  rw [hj z a,hj _ b]

end HaefligerThurston.ThinArray

import TailPushout
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Additivity of commuting copies and the endpoint cancellation

The lower-degree hypothesis is on the domain group. There is no
hypothesis about homology of the ambient group or the inducing maps.
A conjugator may depend on the finite list of labels in a cycle.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Tail Tail.Bar

variable {G H : Type} [Group G] [Group H] {p : ℕ}

lemma vanish_retract (h : Vanishes G p) (f : H →* G) (g : G →* H)
    (e : ∀ x, g (f x) = x) : Vanishes H p := by
  intro n hn l z hz dz
  obtain ⟨w,hw,dw⟩ := h n hn l _ (push_grade f hz) (by rw [← push_diff,dz,map_zero])
  refine ⟨push g w,push_grade _ hw,?_⟩
  have q : g.comp f = MonoidHom.id H := MonoidHom.ext e
  rw [← push_diff,dw,push_comp,q,push_id]

lemma rmap_one (x : ReducedH G p) : rmap (1 : G →* H) p x = 0 := by
  obtain ⟨z,rfl⟩ := cls_surj _ _ x
  rw [rmap_cls]
  suffices e : pushCycle (1 : G →* H) (maps_reduced _) p z = 0 by rw [e,map_zero]
  apply Subtype.ext
  change push (1 : G →* H) z.val = 0
  have e : (1 : G →* H).comp (1 : G →* G) = 1 := rfl
  rw [← e,← push_comp,show push (1 : G →* G) z.val = 0 from z.property.1.2,map_zero]

lemma split_product {f g : G →* H} (h : Vanishes G p) (hp : 0 < p)
    (F : G × G →* H) (hf : ∀ x y, F (x,y) = f x * g y) (z : ReducedH (G × G) p) :
    rmap F p z = rmap f p (rmap (MonoidHom.fst G G) p z) +
      rmap g p (rmap (MonoidHom.snd G G) p z) := by
  let A := (MonoidHom.snd G G).ker
  let B := (MonoidHom.fst G G).ker
  have hu : A ⊔ B = ⊤ := by
    apply top_unique
    rintro ⟨x,y⟩ _
    have hx : (x,1) ∈ A := rfl
    have hy : (1,y) ∈ B := rfl
    simpa using (A ⊔ B).mul_mem (le_sup_left (a:=A) (b:=B) hx) (le_sup_right (a:=A) (b:=B) hy)
  have ha : Vanishes A p := by
    apply vanish_retract h ((MonoidHom.fst G G).comp A.subtype)
      ((MonoidHom.inl G G).codRestrict A (fun _ => rfl))
    exact fun x => Subtype.ext (Prod.ext rfl (show x.val.2 = 1 from x.property).symm)
  have hc : Vanishes (A ⊓ B : Subgroup (G × G)) p := by
    apply vanish_retract h 1 1
    exact fun x => Subtype.ext (Prod.ext (show x.val.1 = 1 from x.property.2).symm
      (show x.val.2 = 1 from x.property.1).symm)
  obtain ⟨⟨x,y⟩,rfl⟩ := Union.assembly_surj hu ha hc hp z
  have hfa : F.comp A.subtype = f.comp ((MonoidHom.fst G G).comp A.subtype) := by
    apply MonoidHom.ext
    intro u
    change F (u.val.1,u.val.2) = f u.val.1
    rw [hf,show u.val.2 = 1 from u.property,map_one,mul_one]
  have hgb : F.comp B.subtype = g.comp ((MonoidHom.snd G G).comp B.subtype) := by
    apply MonoidHom.ext
    intro u
    change F (u.val.1,u.val.2) = g u.val.2
    rw [hf,show u.val.1 = 1 from u.property,map_one,one_mul]
  have hsa : (MonoidHom.snd G G).comp A.subtype = 1 := MonoidHom.ext fun u => u.property
  have hfb : (MonoidHom.fst G G).comp B.subtype = 1 := MonoidHom.ext fun u => u.property
  change rmap F p (rmap A.subtype p x + rmap B.subtype p y) =
    rmap f p (rmap _ p (rmap A.subtype p x + rmap B.subtype p y)) +
      rmap g p (rmap _ p (rmap A.subtype p x + rmap B.subtype p y))
  rw [map_add,map_add,map_add (rmap (MonoidHom.snd G G) p),rmap_comp,rmap_comp,hfa,hgb,
    rmap_comp (MonoidHom.fst G G),rmap_comp (MonoidHom.fst G G),hfb,
    rmap_comp (MonoidHom.snd G G),rmap_comp (MonoidHom.snd G G),hsa,
    rmap_one,rmap_one,add_zero,zero_add,rmap_comp,rmap_comp]

theorem add_copies {f g b : G →* H} (h : Vanishes G p) (hp : 0 < p)
    (he : ∀ x, b x = f x * g x) (z : ReducedH G p) :
    rmap b p z = rmap f p z + rmap g p z := by
  have hc (x y : G) : Commute (f x) (g y) := by
    have hxy := map_mul b y x
    simp only [he,map_mul] at hxy
    apply mul_left_cancel (a:=f y)
    apply mul_right_cancel (b:=g x)
    simpa only [mul_assoc] using hxy
  let F := f.noncommCoprod g hc
  let d := (MonoidHom.id G).prod (MonoidHom.id G)
  have e : F.comp d = b := MonoidHom.ext (fun x => (he x).symm)
  have q := split_product (f:=f) (g:=g) h hp F (fun _ _ => rfl) (rmap d p z)
  rw [rmap_comp,e,rmap_comp (MonoidHom.fst G G),rmap_comp (MonoidHom.snd G G)] at q
  rwa [rmap_comp,rmap_comp] at q


/-- Conjugating on a finite list of labels is enough to move a cycle. -/
theorem local_conjugate {f g : G →* H}
    (h : ∀ s : List G, ∃ t : H, ∀ x ∈ s, t * f x * t⁻¹ = g x)
    (z : ReducedH G p) : rmap f p z = rmap g p z := by
  obtain ⟨v,rfl⟩ := cls_surj _ _ z
  obtain ⟨s,hs⟩ := finite_test H v.val
  obtain ⟨t,ht⟩ := h s
  have h₀ := hs ((MulAut.conj t).toMonoidHom.comp f) g ht
  rw [rmap_cls,rmap_cls,eq_comm,← sub_eq_zero,← map_sub,cls_zero]
  have hw := innerPrism_grade t (push_grade f v.property.1.1)
  refine ⟨_,hw,positive_reduced hw,?_⟩
  have e := inner_homotopy t (push f v.val)
  rwa [← push_diff,show diff G v.val = 0 from v.property.2,map_zero,map_zero,add_zero,
    push_comp,h₀] at e

/-- Subtract the interior copies, comparing the first and last positions. -/
theorem endpoints {f g j u v : G →* H} (h : Vanishes G p) (hp : 0 < p)
    (hu : ∀ x, u x = f x * j x) (hv : ∀ x, v x = g x * j x)
    (he : ∀ s : List G, ∃ t : H, ∀ x ∈ s, t * u x * t⁻¹ = v x)
    (z : ReducedH G p) : rmap f p z = rmap g p z := by
  apply add_right_cancel (b:=rmap j p z)
  rw [← add_copies h hp hu,← add_copies h hp hv]
  exact local_conjugate he z

end HaefligerThurston.ThinArray.Internal

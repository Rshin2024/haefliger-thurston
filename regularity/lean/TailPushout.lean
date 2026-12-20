import TailUnion

/-!
# The integral pushout on the first potentially nonzero homology group

The two maps in the relation are inclusion from the intersection and
minus inclusion from the intersection. Assembly adds the two inclusions.
-/

namespace HaefligerThurston.Tail

open Bar

noncomputable section

variable {E G H L : Type} [Group E] [Group G] [Group H] [Group L]

namespace Bar

abbrev ReducedH (G : Type) [Group G] (n : ℕ) := Homology (reduced G) n

lemma maps_reduced (f : G →* H) : reduced G ≤ (reduced H).comap (push f) := by
  intro z hz
  change low H (push f z) = 0
  have e : (1 : H →* H).comp f = f.comp (1 : G →* G) := by
    apply MonoidHom.ext
    intro g
    exact (map_one f).symm
  rw [low,push_comp,e,← push_comp,show push (1 : G →* G) z = 0 from hz,map_zero]

def rmap (f : G →* H) (n : ℕ) : ReducedH G n →+ ReducedH H n :=
  onHomology f (maps_reduced f) n

lemma rmap_cls (f : G →* H) {n : ℕ} (z : cyc (reduced G) n) :
    rmap f n (cls _ n z) = cls _ n (pushCycle f (maps_reduced f) n z) := rfl

lemma rmap_comp (g : H →* L) (f : G →* H) {n : ℕ} (z : ReducedH G n) :
    rmap g n (rmap f n z) = rmap (g.comp f) n z := by
  obtain ⟨a,rfl⟩ := cls_surj _ _ z
  rw [rmap_cls,rmap_cls,rmap_cls]
  exact congrArg (cls _ n) (Subtype.ext (push_comp g f a.val))

end Bar

namespace Union

variable (A B : Subgroup E) (p : ℕ)

def assembly : ReducedH A p × ReducedH B p →+ ReducedH E p :=
  (rmap A.subtype p).coprod (rmap B.subtype p)

def overlap : ReducedH (A ⊓ B : Subgroup E) p →+ ReducedH A p × ReducedH B p :=
  (rmap (left A B) p).prod (-(rmap (right A B) p))

lemma overlap_assembly (x : ReducedH (A ⊓ B : Subgroup E) p) :
    assembly A B p (overlap A B p x) = 0 := by
  change rmap A.subtype p (rmap (left A B) p x) +
    rmap B.subtype p (-rmap (right A B) p x) = 0
  rw [map_neg,rmap_comp,rmap_comp]
  exact add_neg_cancel _

variable {A B p} [A.Normal]

theorem assembly_surj (h : A ⊔ B = ⊤) (ha : Vanishes A p)
    (hc : Vanishes (A ⊓ B : Subgroup E) p) (hp : 0 < p) :
    Function.Surjective (assembly A B p) := by
  intro x
  obtain ⟨z,rfl⟩ := cls_surj _ _ x
  obtain ⟨u,hu,du,v,hv,dv,w,hw,dw⟩ := generators h ha hc hp z.property.1.1 z.property.2
  let a : cyc (reduced A) p := ⟨u,⟨hu,grade_reduced hp hu⟩,du⟩
  let b : cyc (reduced B) p := ⟨v,⟨hv,grade_reduced hp hv⟩,dv⟩
  refine ⟨(cls _ p a,cls _ p b),?_⟩
  change rmap A.subtype p (cls _ p a) + rmap B.subtype p (cls _ p b) = _
  rw [rmap_cls,rmap_cls,← map_add,eq_comm,← sub_eq_zero,← map_sub]
  exact (cls_zero _).mpr ⟨w,hw,positive_reduced hw,dw⟩

theorem overlap_eq_ker (h : A ⊔ B = ⊤) (ha : Vanishes A p)
    (hc : Vanishes (A ⊓ B : Subgroup E) p) (hp : 0 < p) (cut : Discrete.Cutoff A) :
    (overlap A B p).range = (assembly A B p).ker := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    exact overlap_assembly _ _ _ x
  · rintro ⟨x,y⟩ hxy
    obtain ⟨u,rfl⟩ := cls_surj _ _ x
    obtain ⟨v,rfl⟩ := cls_surj _ _ y
    change rmap A.subtype p (cls _ p u) + rmap B.subtype p (cls _ p v) = 0 at hxy
    rw [rmap_cls,rmap_cls,← map_add,cls_zero] at hxy
    obtain ⟨w,hw,_,dw⟩ := hxy
    obtain ⟨c,gt,dc,⟨a,ha',da⟩,⟨b,hb',db⟩⟩ :=
      relations h ha hc hp cut u.property.1.1 v.property.1.1 v.property.2 hw dw
    let t : cyc (reduced (A ⊓ B : Subgroup E)) p := ⟨c,⟨gt,grade_reduced hp gt⟩,dc⟩
    refine ⟨-cls _ p t,Prod.ext ?_ ?_⟩
    · change rmap (left A B) p (-cls _ p t) = cls _ p u
      rw [map_neg,rmap_cls,eq_comm,eq_neg_iff_add_eq_zero,← map_add]
      exact (cls_zero _).mpr ⟨a,ha',positive_reduced ha',da⟩
    · change -rmap (right A B) p (-cls _ p t) = cls _ p v
      rw [map_neg,neg_neg,rmap_cls,eq_comm,← sub_eq_zero,← map_sub]
      exact (cls_zero _).mpr ⟨b,hb',positive_reduced hb',db⟩

/-- The union formula in degree p. The hypotheses involve no
transgression, exact sequence or prior assertion about the action
on homology. Normality of B is unnecessary for this version. -/
def pushout (h : A ⊔ B = ⊤) (ha : Vanishes A p)
    (hc : Vanishes (A ⊓ B : Subgroup E) p) (hp : 0 < p) (cut : Discrete.Cutoff A) :
    (ReducedH A p × ReducedH B p) ⧸ (overlap A B p).range ≃+ ReducedH E p :=
  (QuotientAddGroup.quotientAddEquivOfEq (overlap_eq_ker h ha hc hp cut)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (assembly_surj h ha hc hp))

theorem pushout_on_pairs (h : A ⊔ B = ⊤) (ha : Vanishes A p)
    (hc : Vanishes (A ⊓ B : Subgroup E) p) (hp : 0 < p) (cut : Discrete.Cutoff A)
    (x : ReducedH A p) (y : ReducedH B p) :
    pushout h ha hc hp cut (QuotientAddGroup.mk' (overlap A B p).range (x,y)) =
      rmap A.subtype p x + rmap B.subtype p y := by
  rw [pushout,AddEquiv.trans_apply,QuotientAddGroup.mk'_apply,QuotientAddGroup.quotientAddEquivOfEq_mk]
  rfl

end Union
end

end HaefligerThurston.Tail

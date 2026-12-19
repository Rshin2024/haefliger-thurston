import SlitShape

/-!
# Identifying the supported groups with the compact marks
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Set Filter Metric Real ThinArray.Internal Tail Tail.Bar

variable {I E F P G H : Type} [Group G] [Group H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {a : Weight I} {p : ℕ}

def restrictEquiv (e : G ≃* H) (A : Subgroup G) (B : Subgroup H)
    (h : ∀ g ∈ A, e g ∈ B) (k : ∀ u ∈ B, e.symm u ∈ A) : A ≃* B where
  toFun g := ⟨e g.val,h g.val g.property⟩
  invFun u := ⟨e.symm u.val,k u.val u.property⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

lemma rmap_inverse (e : G ≃* H) (x : ReducedH G p) :
    rmap e.symm.toMonoidHom p (rmap e.toMonoidHom p x) = x := by
  have eq : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G :=
    MonoidHom.ext (fun g => e.symm_apply_apply g)
  rw [rmap_comp,eq]
  obtain ⟨v,rfl⟩ := cls_surj _ _ x
  rw [rmap_cls]
  exact congrArg (cls _ _) (Subtype.ext (push_id v.val))

lemma rmap_bijective (e : G ≃* H) (p : ℕ) : Function.Bijective (rmap e.toMonoidHom p) :=
  ⟨Function.LeftInverse.injective (rmap_inverse e),
    Function.RightInverse.surjective (rmap_inverse e.symm)⟩

def Coordinates.restrict (B : Coordinates I E F) (a : Weight I)
    (U : Region a E) (V : Region a F)
    (h : U.mark ≤ V.mark.comap (B.maps a))
    (k : V.mark ≤ U.mark.comap (B.rev.maps a)) : U.mark ≃* V.mark :=
  restrictEquiv (B.equiv a) _ _ (fun _ e => h e) (fun _ e => k e)

namespace Profile

variable (A : Profile I P) (h : A.Admissible)

lemma mark_le_thin (a : Weight I) : (A.region h a).mark ≤ (thinRegion a ℝ P).mark :=
  Region.Subset.le (fun _ _ _ _ _ hx => hx.1)

variable [FiniteDimensional ℝ P]

lemma corresponds (x : tails a ℝ P) :
    x ∈ A.group a ↔ (compactEquiv a ℝ P x).val ∈ (A.region h a).mark := by
  obtain ⟨u,hu⟩ := arrays_iff.mp (agent x).property
  have eq : (compactEquiv a ℝ P x).val = (underlying_fast hu.decay).classOf := rfl
  rw [eq,Region.mem]
  constructor
  · intro hx
    let z : A.group a := ⟨x,hx⟩
    obtain ⟨w,hw,hz⟩ := together z
    obtain ⟨R,hr,hR⟩ := hz.support hw
    exact ⟨w,R,hr,hR⟩
  rintro ⟨w,R,hr,hR⟩
  refine ⟨w,R,hr,?_⟩
  filter_upwards [hR] with i hi
  exact fun z hz => hi z (fun he => hz he.2)

def markEquiv (a : Weight I) : A.group a ≃* (A.region h a).mark := by
  let e := compactEquiv a ℝ P
  let f := ((thinRegion a ℝ P).mark.subtype.comp e.toMonoidHom).comp (A.group a).subtype
  let g : A.group a →* (A.region h a).mark :=
    f.codRestrict _ (fun x => (A.corresponds h x.val).mp x.property)
  refine MulEquiv.ofBijective g ⟨?_,?_⟩
  · intro x y he
    exact Subtype.ext (e.injective (Subtype.ext (congrArg (fun z : (A.region h a).mark => z.val) he)))
  intro y
  let v : (thinRegion a ℝ P).mark := ⟨y.val,A.mark_le_thin h a y.property⟩
  obtain ⟨x,hx⟩ := e.surjective v
  have he : (compactEquiv a ℝ P x).val = y.val := congrArg Subtype.val hx
  exact ⟨⟨x,(A.corresponds h x).mpr (he.symm ▸ y.property)⟩,Subtype.ext he⟩

lemma markEquiv_apply (x : A.group a) :
    (A.markEquiv h a x).val = (compactEquiv a ℝ P x.val).val := rfl

theorem coreOK (I P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] : (core I P).Admissible := (Shape.ball I P).ok

lemma core_zone (w : Witness a) (R : ℝ) (i : I) {z : ℝ × P} (hr : 0 ≤ R) :
    z ∈ ((core I P).region (coreOK I P) a).zone w R i ↔
      ‖z‖ ≤ exp (-w.val i)*R := by
  change z ∈ box ℝ P (w.val i) R ∧ z.2 ∈ closedBall (0:P) (exp (-w.val i)*R) ↔ _
  rw [box_iff,mem_closedBall_zero_iff,Prod.norm_def,max_le_iff]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.trans
    (mul_le_of_le_one_left hr (exp_le_one_iff.mpr (neg_nonpos.mpr (w.nonneg i))))⟩,h.2⟩⟩

end Profile
end HaefligerThurston.ThinArray.Slit

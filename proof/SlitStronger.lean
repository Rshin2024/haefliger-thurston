import SlitProfile

/-!
# Strengthening the weight for a cycle in the support subgroup
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Filter ThinArray.Internal Tail Tail.Bar

variable {I P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {A : Profile I P} {a b : Weight I} {w : Witness a} {p : ℕ}

lemma lift_labels {G : Type} [Group G] (hp : 0 < p) (z : ReducedH G p) :
    ∃ s : List G, ∀ {H : Type} [Group H] (f : H →* G), Function.Injective f →
      (∀ x ∈ s, ∃ y, f y = x) → ∃ u, rmap f p u = z := by
  obtain ⟨v,rfl⟩ := cls_surj _ _ z
  obtain ⟨s,hs⟩ := labels (H:=G) v.val
  refine ⟨s,?_⟩
  intro H _ f hinj h
  let r := Function.invFun f
  have hr : r 1 = 1 := (congrArg r (map_one f).symm).trans (Function.leftInverse_invFun hinj _)
  have e : push f (relabel r v.val) = v.val := by
    rw [push,relabel_comp _ hr]
    nth_rw 2 [← relabel_id v.val]
    apply hs
    intro y hy
    obtain ⟨x,rfl⟩ := h _ hy
    exact congrArg f (Function.leftInverse_invFun hinj x)
  have h₀ := relabel_grade r v.property.1.1
  have hd : diff _ (relabel r v.val) = 0 := by
    apply bar_injective hinj
    rw [push_diff,e,map_zero]
    exact v.property.2
  exact ⟨cls _ _ ⟨_,⟨h₀,grade_reduced hp h₀⟩,hd⟩,
    congrArg (cls _ _) (Subtype.ext e)⟩

namespace Profile

lemma agent_germ (x : tails a ℝ P) : germ (agent x).val = x.val := congrArg Subtype.val (agent_eq x)

lemma Held.mem {x : I → Diff (ℝ × P)} (h : A.Held w.val x)
    {z : tails a ℝ P} (e : z.val = germ x) : z ∈ A.group a := by
  refine ⟨w,h.congr ?_⟩
  rw [← germ_eq,agent_germ,e]

lemma together (x : A.group a) :
    ∃ u : Witness a, Over u (agent x.val).val ∧ A.Held u.val (agent x.val).val := by
  obtain ⟨v,hv⟩ := x.property
  obtain ⟨u,hu⟩ := arrays_iff.mp (agent x.val).property
  exact ⟨u.meet v,hu.relax (u.left v),hv.relax (Eventually.of_forall (u.right v))⟩

lemma shared (s : List (A.group a)) :
    ∃ u : Witness a, ∀ x ∈ s, Over u (agent x.val).val ∧ A.Held u.val (agent x.val).val := by
  classical
  choose w hw he using fun x : A.group a => together x
  obtain ⟨u,hu⟩ := common s.toFinset w
  refine ⟨u,?_⟩
  intro x hx
  have hk := hu x (List.mem_toFinset.mpr hx)
  exact ⟨(hw x).relax hk,(he x).relax (Eventually.of_forall hk)⟩

def relax (A : Profile I P) (V : Gap a b) : A.group b →* A.group a :=
  (V.drop.comp (A.group b).subtype).codRestrict _ (fun x => by
    obtain ⟨w,hw⟩ := x.property
    let u : Witness a := ⟨w.val,w.nonneg,w.faster.trans (V.fast.trans V.collar.faster)⟩
    exact Held.mem (w:=u) hw (agent_germ x.val).symm)

lemma relax_inj (V : Gap a b) : Function.Injective (A.relax V) :=
  fun _ _ e => Subtype.ext (Subtype.ext (congrArg (fun x : A.group a => x.val.val) e))

def first (A : Profile I P) (w : Witness a) : A.piece w →* A.group a :=
  ((embed w).comp (A.piece w).subtype).codRestrict _ (fun x =>
    Held.mem (w:=w) x.property (row_eq x.val).symm)

theorem stronger (hp : 0 < p) (z : ReducedH (A.group a) p) :
    ∃ (b : Weight I) (V : Gap a b) (u : ReducedH (A.group b) p), rmap (A.relax V) p u = z := by
  obtain ⟨s,hs⟩ := lift_labels hp z
  obtain ⟨w,hw⟩ := shared s
  obtain ⟨b,⟨V⟩,hb⟩ := insert_gap w
  refine ⟨b,V,hs _ (relax_inj V) ?_⟩
  intro x hx
  let v : Witness b := ⟨w.val,w.nonneg,hb⟩
  let y : arrays b ℝ P := ⟨(agent x.val).val,v,retag (hw _ hx).1 rfl⟩
  have he : project b y ∈ A.group b := Held.mem (w:=v) (hw _ hx).2 rfl
  exact ⟨⟨_,he⟩,Subtype.ext (agent_eq x.val)⟩

end Profile
end HaefligerThurston.ThinArray.Slit

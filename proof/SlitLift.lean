import SlitCore

/-!
# Lifting a cycle and a proposed filling to one common stronger weight

The relation is read after the original inclusions of groups. Those
inclusions are injective on normalized bar chains, so the relation
holds on the lifted labels already.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Filter ThinArray.Internal Tail Tail.Bar
open Assembly.Rates (Dominates)

variable {I P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a b : Weight I} {A : Profile I P} {p : ℕ}

lemma raise_labels {G H : Type} [Group G] [Group H] (f : H →* G) (hf : Function.Injective f)
    {v : Bar G} {n : ℕ} (hv : v ∈ grade G n) {s : List G}
    (hs : ∀ g h : G → G, (∀ x ∈ s, g x = h x) → relabel g v = relabel h v)
    (h : ∀ x ∈ s, ∃ y, f y = x) : ∃ u ∈ grade H n, push f u = v := by
  let r := Function.invFun f
  have hr : r 1 = 1 := (congrArg r (map_one f).symm).trans (Function.leftInverse_invFun hf _)
  refine ⟨_,relabel_grade r hv,?_⟩
  rw [push,relabel_comp _ hr]
  nth_rw 2 [← relabel_id v]
  apply hs
  intro y hy
  obtain ⟨x,rfl⟩ := h _ hy
  exact congrArg f (Function.leftInverse_invFun hf x)

lemma refine_bound {G H : Type} [Group G] [Group H] {f : G →* H}
    (hp : 0 < p) {z : ReducedH G p} (h : rmap f p z = 0) :
    ∃ (s : List G) (t : List H), ∀ {B D : Type} [Group B] [Group D]
      (g : B →* D) (i : B →* G) (j : D →* H), Function.Injective i → Function.Injective j →
      f.comp i = j.comp g → (∀ x ∈ s, ∃ y, i y = x) → (∀ x ∈ t, ∃ y, j y = x) →
      ∃ u : ReducedH B p, rmap i p u = z ∧ rmap g p u = 0 := by
  obtain ⟨v,rfl⟩ := cls_surj _ _ z
  rw [rmap_cls,cls_zero] at h
  obtain ⟨w,hw,_,he⟩ := h
  change diff _ w = push f v.val at he
  obtain ⟨s,hs⟩ := labels (H:=G) v.val
  obtain ⟨t,ht⟩ := labels (H:=H) w
  refine ⟨s,t,?_⟩
  intro B D _ _ g i j hi hj hc h₀ h₁
  obtain ⟨u,hu,eu⟩ := raise_labels i hi v.property.1.1 hs h₀
  obtain ⟨y,hy,ey⟩ := raise_labels j hj hw ht h₁
  have du : diff _ u = 0 := by
    apply bar_injective hi
    rw [push_diff,eu,map_zero]
    exact v.property.2
  have dy : diff _ y = push g u := by
    apply bar_injective hj
    rw [push_diff,ey,he,push_comp,← hc,← push_comp,eu]
  let z' : cyc (reduced B) p := ⟨u,⟨hu,grade_reduced hp hu⟩,du⟩
  refine ⟨cls _ _ z',congrArg (cls _ _) (Subtype.ext eu),?_⟩
  rw [rmap_cls,cls_zero]
  exact ⟨_,hy,positive_reduced hy,dy⟩

namespace Profile

lemma label_witness (s : List (A.group a)) :
    ∃ w : Witness a, ∀ b : Weight I, ∀ V : Gap a b, Dominates w.val b.val →
      ∀ x ∈ s, ∃ y, A.relax V y = x := by
  obtain ⟨w,hw⟩ := shared s
  refine ⟨w,?_⟩
  intro b V hb x hx
  let v : Witness b := ⟨w.val,w.nonneg,hb⟩
  let y : arrays b ℝ P := ⟨(agent x.val).val,v,retag (hw _ hx).1 rfl⟩
  have he : project b y ∈ A.group b := Held.mem (w:=v) (hw _ hx).2 rfl
  exact ⟨⟨_,he⟩,Subtype.ext (agent_eq x.val)⟩

lemma relax_commutes (A : Profile I P) (V : Gap a b) :
    (A.includeCore a).comp ((core I P).relax V) = (A.relax V).comp (A.includeCore b) :=
  MonoidHom.ext fun _ => Subtype.ext rfl

theorem lift_bound (hp : 0 < p) {z : ReducedH (Central a P) p}
    (h : rmap (A.includeCore a) p z = 0) :
    ∃ (b : Weight I) (V : Gap a b) (u : ReducedH (Central b P) p),
      rmap ((core I P).relax V) p u = z ∧ rmap (A.includeCore b) p u = 0 := by
  obtain ⟨s,t,hst⟩ := refine_bound hp h
  obtain ⟨r,hr⟩ := label_witness (A:=core I P) s
  obtain ⟨q,hq⟩ := label_witness (A:=A) t
  obtain ⟨b,⟨V⟩,hb⟩ := insert_gap (r.meet q)
  have h₀ : Dominates r.val b.val :=
    fun M hm => (hb M hm).mono (fun i hi => hi.trans (r.left q i))
  have h₁ : Dominates q.val b.val :=
    fun M hm => (hb M hm).mono (fun i hi => hi.trans (r.right q i))
  exact ⟨b,V,hst (A.includeCore b) ((core I P).relax V) (A.relax V)
    (relax_inj _) (relax_inj _) (A.relax_commutes V) (hr b V h₀) (hq b V h₁)⟩

variable [FiniteDimensional ℝ P]

lemma shrink_core (A : Profile I P) (V : Gap a b) :
    (A.shrink V).comp (A.includeCore b) =
      ((core I P).relax V).comp ((core I P).contract b) :=
  MonoidHom.ext fun _ => Subtype.ext rfl

theorem core_injective (A : Profile I P) (hc : (core I P).Realized)
    (hp : 0 < p) (base : ∀ b : Weight I, Vanishes (Central b P) p) :
    Function.Injective (rmap (A.includeCore a) p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro z hz
  obtain ⟨b,V,u,rfl,hu⟩ := lift_bound hp hz
  have e := congrArg (rmap (A.shrink V) p) hu
  rw [map_zero,rmap_comp,A.shrink_core,← rmap_comp,contraction_identity hc hp base] at e
  exact e

end Profile
end HaefligerThurston.ThinArray.Slit

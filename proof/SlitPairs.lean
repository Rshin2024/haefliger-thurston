import SlitUniformResult

/-!
# Pairing descriptions of the marked chain groups

In each homogeneous degree the kernel of a map of free labels is
generated integrally by differences in individual fibers. This also
applies to the reduced chain groups because such differences are
already reduced.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open AffinePlot Placement.Linear Refinement

variable {M N : Model} {n : ℕ} {z : M.A}

def pairs (M : Model) (n : ℕ) (R : M.obj n → M.obj n → Prop) :=
  AddSubgroup.closure {z | ∃ x y, R x y ∧ z = Model.gen x - Model.gen y}

lemma pairs_grade (M : Model) (n : ℕ) (R : M.obj n → M.obj n → Prop) :
    pairs M n R ≤ M.grade n := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨x,y,_,rfl⟩
  have e : Model.gen x - Model.gen y = Model.red x - Model.red y := by
    rw [Model.red,Model.red,sub_sub_sub_cancel_right]
  rw [e]
  exact AddSubgroup.sub_mem _ (Model.red_mem _) (Model.red_mem _)

lemma pairs_iff (F : Model.Map M N) {R : M.obj n → M.obj n → Prop}
    (h : ∀ x y, R x y ↔ F.f x = F.f y) :
    z ∈ pairs M n R ↔ z ∈ M.grade n ∧ F.linear z = 0 := by
  constructor
  · intro hz
    refine ⟨pairs_grade _ _ _ hz,?_⟩
    have e : pairs M n R ≤ F.linear.ker := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨x,y,hx,rfl⟩
      change F.linear _ = 0
      rw [map_sub,Model.Map.linear_gen,Model.Map.linear_gen,(h _ _).mp hx,sub_self]
    exact e hz
  rintro ⟨hz,he⟩
  let q := QuotientAddGroup.mk' (pairs M n R)
  let lift (k : ℕ) (y : N.obj k) : M.obj k :=
    have : Nonempty (M.obj k) := ⟨M.base k⟩
    Function.invFun (F.f (n:=k)) y
  let g := Model.extend (M:=N) (fun k y => q (Model.gen (lift k y)))
  have e : q z = g (F.linear z) := by
    apply eq_of_span (f:=q) (g:=g.comp F.linear) _ (M.grade_le _ hz)
    rintro _ ⟨x,rfl⟩
    unfold g
    rw [AddMonoidHom.comp_apply,Model.Map.linear_gen,Model.extend_gen,
      ← sub_eq_zero,← map_sub]
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    apply AddSubgroup.subset_closure
    refine ⟨x,lift _ (F.f x),(h _ _).mpr ?_,rfl⟩
    have : Nonempty (M.obj n) := ⟨M.base n⟩
    exact Function.apply_invFun_apply.symm
  rw [he,map_zero] at e
  exact (QuotientAddGroup.eq_zero_iff _).mp e

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a : Weight I} {X : Medium a E}

def Physical (U : Region a E) (x y : X.Plot n) :=
  ∃ (f g : I → Point n → E → E), Represents (fun t => (x.val t).val) f ∧
    Represents (fun t => (y.val t).val) g ∧ ∃ w : Witness a, ∃ R : ℝ, 0 ≤ R ∧
      ∀ᶠ i in Filter.cofinite, ∀ t, ∀ z ∉ U.zone w R i, f i t z = g i t z

lemma representatives (x : X.Plot n) :
    ∃ f : I → Point n → E → E, Represents (fun t => (x.val t).val) f := by
  obtain ⟨_,f,h,_⟩ := SmoothFamily.represents (p:=fun t => (x.val t).val) x.good
  exact ⟨f,h⟩

lemma physical_iff (U : Shape I E) (x y : X.Plot n) :
    Physical (U.solid a) x y ↔
      (X.observations.project (QuotientGroup.mk' ((U.mark a).subgroupOf X.val))).f x =
        (X.observations.project (QuotientGroup.mk' ((U.mark a).subgroupOf X.val))).f y := by
  rw [Medium.project_eq]
  simp only [QuotientGroup.mk'_apply,QuotientGroup.eq]
  constructor
  · rintro ⟨_,_,hf,hg,he⟩
    exact (hf.shape hg U).mpr he
  intro e
  obtain ⟨f,hf⟩ := representatives x
  obtain ⟨g,hg⟩ := representatives y
  exact ⟨f,g,hf,hg,(hf.shape hg U).mp e⟩

lemma exterior_iff (S : I → Set E) (x y : X.Plot n) :
    Physical (exterior a S) x y ↔
      (X.observations.project (QuotientGroup.mk' ((exterior a S).mark.subgroupOf X.val))).f x =
        (X.observations.project (QuotientGroup.mk' ((exterior a S).mark.subgroupOf X.val))).f y := by
  rw [Medium.project_eq]
  simp only [QuotientGroup.mk'_apply,QuotientGroup.eq]
  constructor
  · rintro ⟨_,_,hf,hg,he⟩
    exact (hf.exterior hg S).mpr he
  intro e
  obtain ⟨f,hf⟩ := representatives x
  obtain ⟨g,hg⟩ := representatives y
  exact ⟨f,g,hf,hg,(hf.exterior hg S).mp e⟩

lemma shape_pairs (U : Shape I E) {v : X.model.A} :
    v ∈ (U.kernel X).fit n ↔ v ∈ pairs X.model n (Physical (U.solid a)) := by
  rw [pairs_iff _ (physical_iff U)]
  exact ⟨fun h => ⟨h.1,AddSubgroup.mem_iInf.mp h.2 ()⟩,
    fun h => ⟨h.1,AddSubgroup.mem_iInf.mpr fun _ => h.2⟩⟩

lemma sheet_pairs {J : Type} (U : Shape I E) (S : J → I → Set E) {v : X.model.A} :
    v ∈ (U.selected X S).fit n ↔ v ∈ pairs X.model n (Physical (U.solid a)) ∧
      ∀ j, v ∈ pairs X.model n (Physical (exterior a (S j))) := by
  rw [pairs_iff _ (physical_iff U)]
  have he (j) := pairs_iff (M:=X.model) (n:=n) (z:=v) _ (exterior_iff (X:=X) (S j))
  simp_rw [he]
  constructor
  · intro h
    have e := AddSubgroup.mem_iInf.mp h.2
    exact ⟨⟨h.1,e none⟩,fun j => ⟨h.1,e (some j)⟩⟩
  rintro ⟨h,k⟩
  refine ⟨h.1,AddSubgroup.mem_iInf.mpr ?_⟩
  rintro (_|j)
  · exact h.2
  exact (k j).2

end HaefligerThurston.ThinArray.Slit

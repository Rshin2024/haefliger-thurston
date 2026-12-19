import SlitLayersSum

/-!
# Marked subcomplexes of a translated or disconnected region

The physical region here may have several components. In particular
the center used by a radial profile does not enter the kernel test.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Patch
open Rapid Filter Real AffinePlot Placement.Linear Refinement Tail Tail.Bar TestMap

variable {I E J K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a : Weight I} {n p : ℕ}


variable (U V : Patch a E) (X : Medium a E)

def kernel := TestMap.relative (compact X (region_compatible (U.area)))

def selected (S : J → I → Set E) := TestMap.relative (TestMap.sheet X (region_compatible (U.area))
  (fun j => region_compatible (exterior a (S j))))

def smooth (e : U.mark ≤ X.val) :=
  smoothInclusion (X:=X) (region_compatible (U.area)) e

def supported (e : U.mark ≤ X.val) : Assembly.Domain X.model.complex :=
  imageDomain ((U.kernel X).incl.comp (U.smooth X e))

lemma support_gen (e : U.mark ≤ X.val) {z : X.model.A} :
    z ∈ (U.supported X e).fit n ↔ ∃ v ∈ (compactMedium
      (region_compatible (U.area))).model.grade n, (inside (X:=X)
        (region_compatible (U.area)) e).linear v = z := Iff.rfl

lemma support_mono (h : U.mark ≤ V.mark) (e : U.mark ≤ X.val) (d : V.mark ≤ X.val) :
    Included (U.supported X e) (V.supported X d) := by
  intro k z hz
  obtain ⟨v,hv,rfl⟩ := (U.support_gen X e).mp hz
  let S := compactMedium (region_compatible (U.area))
  let T := compactMedium (region_compatible (V.area))
  let F := Medium.inclusion (X:=S) (Y:=T) h
  exact (V.support_gen X d).mpr ⟨F.linear v,F.grade hv,
    Medium.include_comp (X:=S) (Y:=T) (Z:=X) h d v⟩

lemma kernel_mono (h : U.mark ≤ V.mark) : Included (U.kernel X) (V.kernel X) := by
  intro k z hz
  exact ⟨hz.1,AddSubgroup.mem_iInf.mpr fun _ =>
    kernel_le X h (AddSubgroup.mem_iInf.mp hz.2 ())⟩

lemma selected_mono (S : J → I → Set E) (h : U.mark ≤ V.mark) :
    Included (U.selected X S) (V.selected X S) := by
  intro k z hz
  refine ⟨hz.1,AddSubgroup.mem_iInf.mpr ?_⟩
  rintro (_|j)
  · exact kernel_le X h (AddSubgroup.mem_iInf.mp hz.2 none)
  exact AddSubgroup.mem_iInf.mp hz.2 (some j)

lemma support_included (e : U.mark ≤ X.val) : Included (U.supported X e) (U.kernel X) :=
  image_included (U.smooth X e)

lemma support_iso (e : U.mark ≤ X.val)
    (h : Function.Bijective (Discrete.inclusion ((U.mark).subgroupOf X.val) (n+1))) :
    Function.Bijective ((into (U.support_included X e)).map (n+1)) :=
  image_bijective (U.smooth X e)
    (Medium.include_injective (X:=compactMedium (region_compatible (U.area))) (Y:=X) e)
    (TestMap.inclusion_bijective _ _ h)


variable {X}

lemma physical_pair (U : Patch a E) (x y : X.Plot n) :
    Physical U.area x y ↔
      (X.observations.project (QuotientGroup.mk' (U.mark.subgroupOf X.val))).f x =
        (X.observations.project (QuotientGroup.mk' (U.mark.subgroupOf X.val))).f y := by
  rw [Medium.project_eq]
  simp only [QuotientGroup.mk'_apply,QuotientGroup.eq]
  constructor
  · rintro ⟨_,_,hf,hg,he⟩
    exact (hf.marked hg U.area U.grow).mpr he
  intro e
  obtain ⟨f,hf⟩ := representatives x
  obtain ⟨g,hg⟩ := representatives y
  exact ⟨f,g,hf,hg,(hf.marked hg U.area U.grow).mp e⟩

lemma physical_kernel (U : Patch a E) {v : X.model.A} :
    v ∈ (U.kernel X).fit n ↔ v ∈ pairs X.model n (Physical U.area) := by
  rw [pairs_iff _ (physical_pair U)]
  exact ⟨fun h => ⟨h.1,AddSubgroup.mem_iInf.mp h.2 ()⟩,
    fun h => ⟨h.1,AddSubgroup.mem_iInf.mpr fun _ => h.2⟩⟩



lemma lift_label (e : U.mark ≤ X.val) (x : X.Plot n) :
    Physical (U.area) x (X.model.base n) ↔
      ∃ y, (inside (X:=X) (region_compatible (U.area)) e).f y = x := by
  rw [physical_pair]
  constructor
  · intro he
    have hv (t : Choice I n) : (x.val t).val ∈ U.mark := by
      have h := Medium.project_eq.mp he t
      change QuotientGroup.mk' ((U.mark).subgroupOf X.val) (x.val t) =
        QuotientGroup.mk' ((U.mark).subgroupOf X.val) 1 at h
      rw [map_one,QuotientGroup.mk'_apply,QuotientGroup.eq_one_iff] at h
      exact h
    let y : (compactMedium (region_compatible (U.area))).Plot n :=
      ⟨fun t => ⟨(x.val t).val,hv t⟩,x.good,Subtype.ext (congrArg (fun z : X.val => z.val) x.based)⟩
    exact ⟨y,Observations.Label.ext fun _ => Subtype.ext rfl⟩
  rintro ⟨y,rfl⟩
  exact (inside_image _ e y).trans (Model.Map.based _ _).symm

def generators (X : Medium a E) (n : ℕ) :=
  AddSubgroup.closure {z | ∃ x : X.Plot n, Physical (U.area) x (X.model.base n) ∧
    z = Model.red (M:=X.model) x}

lemma supported_eq (e : U.mark ≤ X.val) (n : ℕ) :
    (U.supported X e).fit n = U.generators X n := by
  apply le_antisymm
  · intro z hz
    obtain ⟨v,hv,rfl⟩ := (U.support_gen X e).mp hz
    apply map_of_span _ hv
    rintro _ ⟨y,rfl⟩
    rw [Model.Map.linear_red]
    exact AddSubgroup.subset_closure ⟨_,(U.lift_label e _).mpr ⟨y,rfl⟩,rfl⟩
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨y,rfl⟩ := (U.lift_label e x).mp hx
  exact (U.support_gen X e).mpr ⟨_,Model.red_mem _,Model.Map.linear_red _ y⟩

theorem solves (U : Patch a E) (X : Medium a E) (e : U.mark ≤ X.val)
    {S : K → I → Set E} (hs : Selected (U.area) S) (hp : 0 < p)
    (h : Vanishes (U.mark) p) (hn : n < p) :
    ∃ T : X.model.A →+ X.model.A, Solves X (U.kernel X) S n T := by
  cases n with
  | zero =>
    refine ⟨0,?_,fun _ _ _ => map_zero _⟩
    intro z hz
    have he : z ∈ X.model.grade 0 := hz.1.1
    rw [Model.grade_zero,AddSubgroup.mem_bot] at he
    rw [he,map_zero,map_zero]
    exact ⟨AddSubgroup.zero_mem _,rfl⟩
  | succ n =>
    let A := (U.mark).subgroupOf X.val
    let B := fun k => (exterior a (S k)).mark.subgroupOf X.val
    obtain ⟨T,g,hT,hg⟩ := Discrete.natural_filling A B
      (restrict_disjoint X.val hs.disjoint) hp
      ((Bar.vanishes_iff _ _).mp (subgroup_vanishing e h)) hn
    refine ⟨X.fill T (n+1),?_,?_⟩
    · intro z hz
      let F := TestMap.compact X (region_compatible (U.area))
      have hy := (TestMap.read F).onCycles (n+1) hz
      have hm : X.observations.vertices z ∈ TestMap.tests F := hy.1.2
      have eq : TestMap.tests F = Discrete.compact A := TestMap.compact_eq _ _
      rw [eq] at hm
      obtain ⟨h₁,h₂,h₃⟩ := hT _ hy.1.1 hm hy.2
      exact X.fill_spec T (F:=F) hz ⟨h₁,eq.symm ▸ h₂⟩ h₃
    exact fun k _ he => X.fill_respects T (QuotientGroup.mk' (B k))
      (X.respects_quotient _ (region_compatible (exterior a (S k)))) (g k) (hg k) he (n+1)

end HaefligerThurston.ThinArray.Slit.Patch

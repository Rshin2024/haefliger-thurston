import SlitPatchDomains

/-!
# Smooth comparison for finite-list families of general support patches

Each component has a fixed common initial patch. The maps below
identify the first possible nonzero homology directly by the inclusion
of compact smooth plots in those initial patches.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Layers
open Rapid Filter Real AffinePlot Placement.Linear Refinement Tail Tail.Bar

variable {I E J K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Weight I} {n p : ℕ} (D : Layers a E J) (X : Medium a E)

def relative : System J X.model.complex where
  stage s := (D.patch s).kernel X
  mono e := Patch.kernel_mono _ _ _ (D.mono e).le

def selected (S : K → I → Set E) : System J X.model.complex where
  stage s := (D.patch s).selected X S
  mono e := Patch.selected_mono _ _ _ _ (D.mono e).le

def source (h : D.Within X) : System J X.model.complex where
  stage s := (D.patch s).supported X (h s)
  mono e := Patch.support_mono _ _ _ (D.mono e).le _ _

lemma stage_inc (h : D.Within X) (s : Finset J) :
    Included ((D.source X h).stage s) ((D.relative X).stage s) :=
  Patch.support_included _ _ _

def inclusion (h : D.Within X) :=
  into ((D.source X h).included (D.relative X) (D.stage_inc X h))

lemma source_iff (h : D.Within X) {z : X.model.A} :
    z ∈ (D.source X h).union.fit n ↔ ∃ s, z ∈ (D.patch s).generators X n := by
  rw [System.union_mem]
  exact exists_congr (fun s => by rw [← Patch.supported_eq _ (h s)];rfl)

lemma relative_iff {z : X.model.A} : z ∈ (D.relative X).union.fit n ↔
    ∃ s, z ∈ pairs X.model n (Physical (D.patch s).area) := by
  rw [System.union_mem]
  exact exists_congr (fun _ => Patch.physical_kernel _)

lemma selected_iff (S : K → I → Set E) {z : X.model.A} :
    z ∈ (D.selected X S).union.fit n ↔ z ∈ (D.relative X).union.fit n ∧
      ∀ k, z ∈ pairs X.model n (Physical (exterior a (S k))) := by
  rw [System.union_mem,System.union_mem,← exists_and_right]
  apply exists_congr
  intro s
  have he (k) := pairs_iff (M:=X.model) (n:=n) (z:=z) _ (exterior_iff (X:=X) (S k))
  simp_rw [he]
  constructor
  · intro hz
    have e := AddSubgroup.mem_iInf.mp hz.2
    exact ⟨⟨hz.1,AddSubgroup.mem_iInf.mpr fun _ => e none⟩,fun k => ⟨hz.1,e (some k)⟩⟩
  rintro ⟨h,k⟩
  refine ⟨h.1,AddSubgroup.mem_iInf.mpr ?_⟩
  rintro (_|j)
  · exact AddSubgroup.mem_iInf.mp h.2 ()
  exact (k j).2

theorem comparison (e : D.Within X) (h : D.Resolves p) (hp : 0 < p) (hn : n+1 ≤ p) :
    Function.Bijective ((D.inclusion X e).map (n+1)) := by
  apply System.comparison
  intro s
  exact (D.patch s).support_iso X (e s)
    (restrict_comparison (e s) (D.patch s).localize.cutoff hp (h s).lower hn)

theorem lower (e : D.Within X) (h : D.Resolves p) (hp : 0 < p) (hn : n < p) :
    Subsingleton ((D.relative X).union.C.H n) := by
  apply System.vanishes
  intro s
  exact TestMap.compact_vanishes X (region_compatible (D.patch s).area)
    (Discrete.compact_vanishes _ hp ((Bar.vanishes_iff _ _).mp
      (subgroup_vanishing (e s) (h s).lower)) hn)

theorem selected_zero (e : D.Within X) (h : D.Resolves p) {S : K → I → Set E} (hs : D.Inside S)
    (k : K) (hp : 0 < p) (hn : n ≤ p) :
    Subsingleton ((D.selected X S).union.C.H n) := by
  apply System.vanishes
  intro s
  exact TestMap.selected_vanishes X (region_compatible (D.patch s).area)
    (fun k => region_compatible (exterior a (S k)))
    (restrict_selected (e s) (hs s).disjoint hp (h s).lower k hn)

def base (D : Layers a E J) :=
  TestMap.compactMedium (region_compatible (D.patch ∅).area)

def via (e : D.Within X) (s : Finset J) :
    Assembly.ChainMap D.base.model.complex ((D.relative X).stage s).C :=
  ((D.patch s).smooth X (e s)).comp
    (Medium.inclusion (X:=D.base) (Y:=TestMap.compactMedium (region_compatible (D.patch s).area))
      (D.mono (Finset.empty_subset s)).le).chain

def first (e : D.Within X) := (D.relative X).initial (D.via X e)

lemma via_equal (e : D.Within X) (s : Finset J) :
    (D.via X e s).f = (D.via X e ∅).f := by
  apply AddMonoidHom.ext
  intro z
  let W := fun s => TestMap.compactMedium (region_compatible (D.patch s).area)
  exact (Medium.include_comp (X:=D.base) (Y:=W s) (Z:=X) (D.mono (Finset.empty_subset s)).le
    (e s) z).trans (Medium.include_comp (X:=D.base) (Y:=W ∅) (Z:=X)
      (D.mono (Finset.empty_subset ∅)).le (e ∅) z).symm

theorem first_bijective (e : D.Within X) (h : D.Resolves (p+1)) :
    Function.Bijective ((D.first X e).map (p+1)) := by
  apply System.initial_bijective _ _ _ (D.via_equal X e)
  intro s
  let W := TestMap.compactMedium (region_compatible (D.patch s).area)
  let F := (D.patch s).smooth X (e s)
  let G := (Medium.inclusion (X:=D.base) (Y:=W) (D.mono (Finset.empty_subset s)).le).chain
  have hF := TestMap.inclusion_bijective (X:=X) (region_compatible (D.patch s).area) (e s)
    (restrict_comparison (e s) (D.patch s).localize.cutoff (Nat.succ_pos _) (h s).lower le_rfl)
  have hG := Medium.inclusion_bijective (X:=D.base) (Y:=W)
    (D.mono (Finset.empty_subset s)).le (h s).compare
  have he : ⇑((D.via X e s).map (p+1)) = ⇑(F.map (p+1)) ∘ ⇑(G.map (p+1)) :=
    funext (fun _ => Assembly.ChainMap.comp_map _ _ _ _)
  rw [he]
  exact hF.comp hG

end HaefligerThurston.ThinArray.Slit.Layers

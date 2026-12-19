import FourierSlotNatural
/-!
# Selected top-degree fillings preserving all other sheet equations on the smooth complex
-/
noncomputable section
namespace HaefligerThurston.Fourier.Slot
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ}
    {x y : Point n→Equiv.Perm (Space ι)}

namespace Rect.Natural
open Tail Tail.Bar
variable {I E J B : Type} [Group E] {p n : ℕ}

theorem natural (A : Subgroup E) [A.Normal] (H : J→Subgroup E) [∀ j,(H j).Normal]
    (hd : Disjoint (⨆ j,H j) A) (hp : 0<p)
    (ha : ∀ i, 0< i → i<p → Subsingleton (Homology (reduced A) i)) (k : J) :
    ∃ f : Tail.Bar E →+ Tail.Bar E, ∃ g : ∀j,Tail.Bar (E ⧸ H j) →+ Tail.Bar (E ⧸ H j),
      (∀ z∈grade E p, z∈Discrete.compact A → diff E z=0 →
        push (QuotientGroup.mk' (H k)) z=0 →
        f z∈grade E (p+1) ∧ f z∈Discrete.compact A ∧ diff E (f z)=z) ∧
      (∀j z,push (QuotientGroup.mk' (H j)) (f z)=g j (push (QuotientGroup.mk' (H j)) z)) := by
  let S := LeftSection.forQuotient A (⨆ j,H j) hd
  let _ : ∀ t, ((H t).map (QuotientGroup.mk' A)).Normal := fun t => S.image_normal (H t)
  let D (t : J) := S.lower (H t) (le_iSup H t)
  let F (t : J) : S.chart.Square (D t) := S.sheet (H t) (le_iSup H t)
  have hv : Vanishes (QuotientGroup.mk' A).ker p := by
    rw [QuotientGroup.ker_mk']
    exact (vanishes_iff A p).mpr ha
  obtain ⟨T,P⟩ := partial_exists hp hv
  exact ⟨S.chart.solve T p,fun t => (D t).solve T p,
    fun _ hz hs dz e => solve (F k) P hz hs dz e,fun j z => (F j).push_solve T p z⟩

open ThinArray ThinArray.Slit
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {a : Weight I} {M : Medium a X} {S : J→I→Set X}

theorem smooth (U : Patch a X) (e : U.mark ≤ M.val)
    (hs : Selected U.area S) (hp : 0<p) (h : Vanishes U.mark p) (k : J) :
    ∃ T : M.model.A →+ M.model.A,
      (∀ z∈(U.kernel M).C.cycles p, (sheetMap M (S k)).linear z=0 →
        T z∈(U.kernel M).fit (p+1) ∧ M.model.d (T z)=z) ∧
      ∀ j z,(sheetMap M (S j)).linear z=0 → (sheetMap M (S j)).linear (T z)=0 := by
  cases p with
  | zero => omega
  | succ n =>
    let A := U.mark.subgroupOf M.val
    let B := fun j => (exterior a (S j)).mark.subgroupOf M.val
    obtain ⟨T,g,hT,hg⟩ := natural A B (restrict_disjoint M.val hs.disjoint) hp
      ((Bar.vanishes_iff _ _).mp (subgroup_vanishing e h)) k
    refine ⟨M.fill T (n+1),?_,?_⟩
    · intro z hz z₀
      let F := TestMap.compact M (region_compatible U.area)
      have hy := (TestMap.read F).onCycles (n+1) hz
      have hm : M.observations.vertices z ∈ TestMap.tests F := hy.1.2
      have eq : TestMap.tests F = Discrete.compact A := TestMap.compact_eq _ _
      rw [eq] at hm
      have h₀ : push (QuotientGroup.mk' (B k)) (M.observations.vertices z)=0 := by
        rw [←Observations.vertex_project]
        unfold sheetMap at z₀
        unfold B
        rw [z₀,map_zero]
      obtain ⟨h₁,h₂,h₃⟩ := hT _ hy.1.1 hm hy.2 h₀
      exact M.fill_spec T (F:=F) hz ⟨h₁,eq.symm ▸ h₂⟩ h₃
    exact fun j _ he => M.fill_respects T (QuotientGroup.mk' (B j))
      (M.respects_quotient _ (region_compatible (exterior a (S j)))) (g j) (hg j) he (n+1)

end Rect.Natural

end HaefligerThurston.Fourier.Slot

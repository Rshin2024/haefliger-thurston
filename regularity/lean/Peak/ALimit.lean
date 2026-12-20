import Peak.AOrbitDefs
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.Finite

/-! Passing from tests on finite actor sets to one global increment law. -/
noncomputable section
namespace Peak.A
open Filter
open scoped Topology

variable {d : Shape} {F : Fin d.p → El d} {H : Finset (El d)} {K : El d → ℝ} {B : ℝ}

private lemma bounded_coord {ι : Type} (u : Ultrafilter ι) (v : ι → ℝ) (C : ℝ)
    (hv : ∀ j, |v j| ≤ C) :
    ∃ a : ℝ, |a| ≤ C ∧ Tendsto v u.toFilter (𝓝 a) := by
  have hmem : Set.Icc (-C) C ∈ u.map v := by
    rw [Ultrafilter.mem_map]
    change ∀ᶠ j in u.toFilter, v j ∈ Set.Icc (-C) C
    exact Eventually.of_forall (fun j => abs_le.mp (hv j))
  obtain ⟨a, ha, hlim⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hmem
  exact ⟨a, abs_le.mpr ha, hlim⟩

section Separation

variable {ι : Type} {u : Filter ι} {v : ι → Alpha d} {α : Alpha d}

/-- A single unequal increment witnesses separation on an eventual set. -/
private lemma eventual_separation
    (hlim : ∀ g a i, Tendsto (fun j => inc (v j) g a i) u (𝓝 (inc α g a i)))
    {a b : El d} (h : ¬ Same α a b) :
    ∀ᶠ j in u, ¬ Same (v j) a b := by
  unfold Same at h
  obtain ⟨g, hg⟩ := not_forall.mp h
  obtain ⟨i, hi⟩ := not_forall.mp hg
  have he := ((hlim g a i).sub (hlim g b i)).eventually_ne (sub_ne_zero.mpr hi)
  exact he.mono fun _ hj hsame => hj (sub_eq_zero.mpr (hsame g i))

private lemma eventual_pairwise
    (hlim : ∀ g a i, Tendsto (fun j => inc (v j) g a i) u (𝓝 (inc α g a i)))
    (s : Finset (El d))
    (hp : Set.Pairwise (↑s : Set (El d)) (fun a b => ¬ Same α a b)) :
    ∀ᶠ j in u, Set.Pairwise (↑s : Set (El d)) (fun a b => ¬ Same (v j) a b) := by
  have all : ∀ᶠ j in u, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ¬ Same (v j) a b := by
    refine (eventually_all_finset s).mpr fun a ha => ?_
    refine (eventually_all_finset s).mpr fun b hb => ?_
    by_cases e : a = b
    · exact Eventually.of_forall fun _ hne => (hne e).elim
    exact (eventual_separation hlim (hp ha hb e)).mono fun _ hj _ => hj
  exact all.mono fun _ hj _ ha _ hb hab => hj _ ha _ hb hab

end Separation

/-- Use one cofinal ultrafilter on finite actor sets for every real coordinate.
Every finite family of distinct limit classes is eventually separated. -/
theorem laws_limit
    (h : ∀ S : Finset (El d), ∃ α : Alpha d, Laws F H K B (↑S : Set (El d)) α) :
    ∃ α : Alpha d, Laws F H K B Set.univ α := by
  classical
  choose v hv using h
  let u : Ultrafilter (Finset (El d)) := Ultrafilter.of atTop
  have hu : u.toFilter ≤ atTop := Ultrafilter.of_le _
  have hsub (s : Finset (El d)) :
      ∀ᶠ S : Finset (El d) in u.toFilter, (↑s : Set (El d)) ⊆ (↑S : Set (El d)) :=
    (eventually_ge_atTop s).filter_mono hu
  have hmem (a : El d) : ∀ᶠ S : Finset (El d) in u.toFilter, a ∈ (↑S : Set (El d)) :=
    (hsub {a}).mono fun _ hs => hs (Finset.mem_singleton_self a)
  choose α hα hcoord using fun (g : El d) (i : Fin d.p) =>
    bounded_coord u (fun S => v S g i) (K g) (fun S => (hv S).bound g i)
  have hlim (g a : El d) (i : Fin d.p) :
      Tendsto (fun S => inc (v S) g a i) u.toFilter (𝓝 (inc α g a i)) :=
    (hcoord (g*a) i).sub (hcoord a i)
  refine ⟨α, hα, ?_, ?_, ?_, ?_⟩
  · intro g hg a _ i
    apply tendsto_nhds_unique_of_eventuallyEq (hlim g a i) tendsto_const_nhds
    exact (hmem a).mono fun S ha => (hv S).zero g hg a ha i
  · intro j i
    apply tendsto_nhds_unique_of_eventuallyEq (hlim (F j) 1 i) tendsto_const_nhds
    exact Eventually.of_forall fun S => (hv S).hit j i
  · intro a _
    by_cases e : Same α a 1
    · exact Or.inl e
    refine Or.inr fun j i => ?_
    apply tendsto_nhds_unique_of_eventuallyEq (hlim (F j) a i) tendsto_const_nhds
    filter_upwards [hmem a, eventual_separation hlim e] with S ha hne
    exact ((hv S).support a ha).resolve_left hne j i
  · intro g hg i s _ hp
    have hsum := tendsto_finsetSum s (f := fun a S => |inc (v S) g a i| ^ d.p)
      (fun a _ => (hlim g a i).abs.pow d.p)
    apply le_of_tendsto hsum
    filter_upwards [hsub s, eventual_pairwise hlim s hp] with S hs hpair
    exact (hv S).energy g hg i s hs hpair

end Peak.A

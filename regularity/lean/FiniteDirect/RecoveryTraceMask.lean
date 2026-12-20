import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Smooth separation of two disjoint closed parameter sets -/

noncomputable section
namespace FiniteDirect.Recovery
open Set Filter Function
open scoped Topology ContDiff

theorem smooth_mask {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {K L : Set V} (hk : IsClosed K) (hl : IsClosed L)
    (hkl : Disjoint K L) :
    ∃ f : V → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, f x ∈ Icc 0 1) ∧
      (∀ x ∈ K, ∀ᶠ y in 𝓝 x, f y = 1) ∧
      (∀ x ∈ L, ∀ᶠ y in 𝓝 x, f y = 0) := by
  obtain ⟨U,ho,hu,hs⟩ := normal_exists_closure_subset hk hl.isOpen_compl
    (Set.disjoint_left.mp hkl : K ⊆ Lᶜ)
  obtain ⟨W,hw,hkw,hwu⟩ := normal_exists_closure_subset hk ho hu
  obtain ⟨a,ea,ha,ra⟩ := ho.exists_contDiff_support_eq (n:=⊤)
  obtain ⟨b,eb,hb,rb⟩ := isClosed_closure.isOpen_compl.exists_contDiff_support_eq
    (s := (closure W)ᶜ) (n:=⊤)
  have an (x : V) : 0 ≤ a x := (ra (mem_range_self _)).1
  have bn (x : V) : 0 ≤ b x := (rb (mem_range_self _)).1
  have ap (x : V) (hx : x ∈ U) : 0 < a x := by
    have ht : x ∈ support a := by rwa [ea]
    exact lt_of_le_of_ne (an _) (Ne.symm ht)
  have dp (x : V) : 0 < a x + b x := by
    by_cases hx : x ∈ U
    · exact add_pos_of_pos_of_nonneg (ap x hx) (bn _)
    have ht : x ∈ support b := by rw [eb]; exact fun e => hx (hwu e)
    exact add_pos_of_nonneg_of_pos (an _) (lt_of_le_of_ne (bn _) (Ne.symm ht))
  refine ⟨fun x => a x / (a x + b x),ha.div (ha.add hb) (fun x => (dp x).ne'),?_,?_,?_⟩
  · exact fun x => ⟨div_nonneg (an x) (dp x).le,
      (div_le_one (dp x)).mpr (le_add_of_nonneg_right (bn x))⟩
  · intro x hx
    filter_upwards [hw.mem_nhds (hkw hx)] with y hy
    have hy' : y ∈ closure W := subset_closure hy
    have hby : b y = 0 := by
      by_contra hn
      exact (show y ∈ (closure W)ᶜ by rw [← eb];exact hn) hy'
    rw [hby,add_zero,div_self (ap y (hwu hy')).ne']
  intro x hx
  have hu' : x ∈ (closure U)ᶜ := fun e => hs e hx
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hu'] with y hy
  have hay : a y = 0 := by
    by_contra hn
    exact hy (subset_closure (show y ∈ U by rw [← ea]; exact hn))
  rw [hay,zero_div]

end FiniteDirect.Recovery

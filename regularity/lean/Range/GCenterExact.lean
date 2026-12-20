import Range.GCenter
import Mathlib.Tactic.Linarith

/-! # Separating moving centers relative to a prescribed closed region

A finite family of distinct centers has one positive separation bound on
any compact parameter set where it is injective. A small perturbation can
therefore be blended with the original centers throughout that set.
-/
noncomputable section
namespace HTRange.Geo
open FiniteTransport Filter Set
open scoped Topology

/-- A common strict lower bound, including the vacuous cases of an empty
parameter set or fewer than two centers. -/
theorem gap {n h m : ℕ} (c : Δ h → Fin m → E n)
    (hc : ∀ i, Continuous (fun t => c t i)) (S : Set (Δ h)) (hS : IsCompact S)
    (hi : ∀ t ∈ S, Function.Injective (c t)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ S, ∀ i j, i ≠ j → δ < dist (c t i) (c t j) := by
  let U := {z : Δ h × ℝ | ∀ i j, i ≠ j → z.2 < dist (c z.1 i) (c z.1 j)}
  have ho : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases e : i = j
    · exact Eventually.of_forall fun _ hne => (hne e).elim
    have hd : Continuous (fun w : Δ h × ℝ => dist (c w.1 i) (c w.1 j)) :=
      ((hc i).comp continuous_fst).dist ((hc j).comp continuous_fst)
    exact ((isOpen_lt continuous_snd hd).eventually_mem (hz i j e)).mono fun _ h _ => h
  have sub : S ×ˢ ({0} : Set ℝ) ⊆ U := by
    rintro ⟨t,r⟩ ⟨ht,hr⟩
    change r = 0 at hr
    subst r
    exact fun i j hij => dist_pos.mpr ((hi t ht).ne hij)
  obtain ⟨V,W,_,hw,hv,h₀,hu⟩ := generalized_tube_lemma hS isCompact_singleton ho sub
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (h₀ (mem_singleton 0)))
  have hm : r/2 ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  exact ⟨r/2,half_pos hr,fun t ht => hu (show (t,r/2) ∈ V ×ˢ W from ⟨hv ht,hs hm⟩)⟩

/-- Perturb where required, keeping the original centers wherever the
interpolation parameter is zero. -/
theorem match_centers {n h m : ℕ} (hh : h < n) (c : Δ h → Fin m → E n)
    (hc : ∀ i, Continuous (fun t => c t i)) (v : Δ h → ℝ) (hv : Continuous v)
    (hr : ∀ t, v t ∈ Set.Icc (0:ℝ) 1)
    (S : Set (Δ h)) (hS : IsCompact S) (hs : ∀ t, v t < 1 → t ∈ S)
    (hi : ∀ t ∈ S, Function.Injective (c t)) :
    ∃ b : Δ h → Fin m → E n, (∀ i, Continuous (fun t => b t i)) ∧
      (∀ t, Function.Injective (b t)) ∧ ∀ t, v t = 0 → b t = c t := by
  obtain ⟨δ,hδ,hgap⟩ := gap c hc S hS hi
  obtain ⟨f,hf,hf',hclose⟩ := separate_centers hh c hc (δ/4) (by linarith)
  let b (t : Δ h) (i : Fin m) := c t i + v t • (f t i - c t i)
  have hb (t : Δ h) (i : Fin m) : dist (b t i) (c t i) < δ/4 := by
    unfold b
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (hr t).1]
    apply lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hr t).2)
    rw [← dist_eq_norm]
    exact hclose t i
  refine ⟨b,fun i => (hc i).add (hv.smul ((hf i).sub (hc i))),?_,?_⟩
  · intro t
    by_cases ht : v t = 1
    · have eq : b t = f t := by
        funext i
        unfold b
        rw [ht,one_smul,add_comm,sub_add_cancel]
      rw [eq]
      exact hf' t
    have hst := hs t (lt_of_le_of_ne (hr t).2 ht)
    intro i j he
    by_contra hij
    have htri := dist_triangle (c t i) (b t i) (c t j)
    have hleft := hb t i
    have hright := hb t j
    rw [dist_comm] at hleft
    rw [← he] at hright
    linarith [hgap t hst i j hij]
  · intro t ht
    funext i
    simp only [b,ht,zero_smul,add_zero]

end HTRange.Geo

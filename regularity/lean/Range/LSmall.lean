import Range.Base
import FiniteCritical.ComponentStraight
import FiniteCritical.ComponentSubdivision

/-!
# Uniform smallness and realization for compactly supported spatial jets

A zero reference parameter controls all jets on nearby slices. Only
spatial differentiability is required. At positive order a common small
bound gives a family of actual permutations by adding the displacement
to the identity.
-/

noncomputable section
namespace HTRange.Local
open FiniteTransport Critical.Component FiniteOrderTools.Rapid
open Metric Set Filter
open scoped Topology

variable {n r : ℕ}

section Uniform
variable {T : Type} [MetricSpace T] [CompactSpace T]

private theorem uniform_order {f : T → E n → E n} (hf : Jets r f)
    {D : Set (E n)} (hd : IsCompact D) (off : ∀ t x, x ∉ D → f t x = 0)
    (k : ℕ) (hk : k ≤ r) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t s, dist t s < δ → (∀ x, f s x = 0) →
      ∀ x, ‖iteratedFDeriv ℝ k (f t) x‖ ≤ ε := by
  let j (p : T × E n) := ‖iteratedFDeriv ℝ k (f p.1) p.2‖
  have hj : Continuous j := (hf.joint k hk).norm
  have hu := (isCompact_univ.prod hd).uniformContinuousOn_of_continuous hj.continuousOn
  obtain ⟨δ,hδ,hclose⟩ := Metric.uniformContinuousOn_iff.mp hu ε he
  refine ⟨δ,hδ,?_⟩
  intro t s hts hs x
  by_cases hx : x ∈ D
  · have hp : dist (t,x) (s,x) < δ := by
      rw [Prod.dist_eq,dist_self,max_lt_iff]
      exact ⟨hts,hδ⟩
    have hz : f s =ᶠ[𝓝 x] 0 := Eventually.of_forall hs
    have hjz : j (s,x) = 0 :=
      le_antisymm (vanished hz k k le_rfl) (norm_nonneg _)
    have h := hclose (t,x) ⟨mem_univ _,hx⟩ (s,x) ⟨mem_univ _,hx⟩ hp
    rw [hjz,dist_zero_right,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ j (t,x) from norm_nonneg _)] at h
    exact h.le
  · have hz : f t =ᶠ[𝓝 x] 0 := by
      filter_upwards [hd.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact off t y hy
    exact (vanished hz k k le_rfl).trans he.le

/-- Choose the radius simultaneously for all derivatives through order r.
The zero slice is allowed to depend on the pair of parameters. -/
theorem uniform_jets_bound {f : T → E n → E n} (hf : Jets r f)
    {D : Set (E n)} (hd : IsCompact D) (off : ∀ t x, x ∉ D → f t x = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t s, dist t s < δ → (∀ x, f s x = 0) →
      Size (f t) r ε := by
  choose d hd' h using fun k : Fin (r+1) =>
    uniform_order hf hd off k.val (Nat.le_of_lt_succ k.isLt) he
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ d Finset.univ_nonempty
  refine ⟨d i, hd' i, ?_⟩
  intro t s hts hs x k hk
  let j : Fin (r+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  exact h j t s (hts.trans_le (hi j (Finset.mem_univ _))) hs x

theorem uniform_jets {f : T → E n → E n} (hf : Jets r f)
    {D : Set (E n)} (hd : IsCompact D) (off : ∀ t x, x ∉ D → f t x = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t s, dist t s < δ → (∀ x, f s x = 0) →
      Size (f t) r (1/2) :=
  uniform_jets_bound hf hd off (by norm_num)

end Uniform

/-- Realize a small displacement on a fixed compact support, with continuous
forward jets and finite-order inverses. Dimension zero is included. -/
theorem realize_small {T : Type} [TopologicalSpace T] {f : T → E n → E n}
    (hr : 1 ≤ r) (hf : Jets r f) {D : Set (E n)} (hd : IsCompact D)
    (off : ∀ t x, x ∉ D → f t x = 0) (hs : ∀ t, Size (f t) r (1/2)) :
    ∃ p : T → Equiv.Perm (E n), Family r p ∧ (∀ t x, p t x = x + f t x) := by
  rcases subsingleton_or_nontrivial (E n) with h | h
  · exact ⟨fun _ => 1, Family.one r, fun _ _ => h.elim _ _⟩
  obtain ⟨R,hR⟩ := hd.isBounded.subset_closedBall (0 : E n)
  have hsupp : ∀ t, ∀ x ∉ closedBall (0 : E n) R, f t x = 0 :=
    fun t x hx => off t x (fun hmem => hx (hR hmem))
  obtain ⟨p,hp,-,he⟩ := Critical.Component.realize hr
    (by norm_num : (1:ℝ)/2 < 1) hf hsupp hs
  refine ⟨p,hp,fun t x => ?_⟩
  rw [Critical.Pack.perm_eq_add_disp (p t) x,he t]

end HTRange.Local

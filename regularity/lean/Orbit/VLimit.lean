import Orbit.VInterface
import Orbit.VPower
import Orbit.VLow
import Orbit.VWeak

/-! # Convert a common subsequence of polynomial columns into a single column -/

noncomputable section
namespace HTOrbit.V
open Filter
open scoped ENNReal Topology

variable {G J : Type} [Group G] [Countable G] {s : Space G}
    {K : J → s.X → G → ℝ} {S : Set s.X} {E : J → Set s.X}

theorem Rows.selected (h : Rows s K) (ε : ℝ) (x : s.X) (hx : x ∈ S)
    (v : H (s.O x)) (hv : ‖v‖ ≤ 1) (hd : 1 - ε ≤ v (s.o x))
    (hs : ∀ a : s.O x, s.T a.val x ∉ S → v a = 0)
    (hk : ∀ j, Summable (fun a : s.O x => (inner ℝ (h.row j x a) v)^2)) :
    Selected s K S ε x v := by
  refine ⟨hx, hd, ?_, fun a ha => Classical.byContradiction fun h' => ha (hs a h'), ?_, ?_⟩
  · intro D
    refine ((sq_summable v).sum_le_tsum D (fun _ _ => sq_nonneg _)).trans ?_
    rw [sq_tsum]
    simpa using pow_le_pow_left₀ (norm_nonneg v) hv 2
  · exact fun j u => inner_summable (h.row j x u) v
  · simp only [inner_tsum] at hk
    exact hk

variable [Countable J]

theorem Trunc.limit (b : Trunc s K S E) (h : Rows s K) (ε : ℝ) (he : 0 < ε)
    (x : s.X) (hx : x ∈ S) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hdiag : ∀ m, b.loss (φ m) x ≤ ENNReal.ofReal ε)
    (hc : ∀ j, ∃ C : ℝ, ∀ m, h.lowCost j (E j) (b.P (φ m)) x ≤ ENNReal.ofReal C) :
    ∃ v : s.O x → ℝ, Selected s K S ε x v := by
  let v (m : ℕ) := b.vec (φ m) x
  let allowed := {a : s.O x | s.T a.val x ∈ S}
  let high (j : J) := {a : s.O x | s.T a.val x ∈ E j}
  have d (m : ℕ) : 1 - ε ≤ v m (s.o x) := by
    have hi := (ENNReal.ofReal_le_ofReal_iff he.le).mp (hdiag m)
    unfold v
    linarith
  have lim (j : J) (a : s.O x) (ha : a ∈ high j) :
      Tendsto (fun m => inner ℝ (h.row j x a) (v m)) atTop (𝓝 0) :=
    (b.annihilate h x hx j a ha).comp hφ.tendsto_atTop
  have bd (j : J) : ∃ C : ℝ, ∀ m, ∀ F : Finset (s.O x), (∀ u ∈ F, u ∉ high j) →
      ∑ u ∈ F, (inner ℝ (h.row j x u) (v m))^2 ≤ C := by
    obtain ⟨C,hC⟩ := hc j
    refine ⟨max C 0, fun m F hF => h.lowCost_finite j (E j) (b.P (φ m)) x ?_
      (le_max_right _ _) F hF⟩
    exact (hC m).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  obtain ⟨w, hw, hd, hs, hk⟩ := weak_column v (s.o x) ε allowed (fun j => h.row j x) high
    (fun m => b.vec_norm (φ m) x) d (fun m => b.vec_support (φ m) x hx) lim bd
  exact ⟨w, h.selected ε x hx w hw hd hs hk⟩

end HTOrbit.V

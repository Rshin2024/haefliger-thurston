import Orbit.Base
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Countably many disjoint patches with summable displacement jets

Uniform summability differentiates the forward and inverse displacement
series even at limit points of the patches. Disjointness is used only for
the value identities and the inverse laws.
-/

noncomputable section
namespace HTOrbit.M
open FiniteOrderTools.Rapid Critical.Shift
open scoped ContDiff

variable {d : Shape}

private def patchFn (f : Maps d) : E d → E d :=
  (fun x : E d => ∑' i, (f i x - x)) + (id : E d → E d)

private theorem patchFn_fixed {f : Maps d} {x : E d} (h : ∀ i, f i x = x) :
    patchFn f x = x := by
  simp [patchFn, h]

private theorem patchFn_on {s : ℕ → Set (E d)}
    (hs : Pairwise (fun i j => Disjoint (s i) (s j)))
    {f : Maps d} (hf : ∀ i, Supported (s i) (f i))
    {i : ℕ} {x : E d} (hx : x ∈ s i) :
    patchFn f x = f i x := by
  change (∑' j, (f j x - x)) + x = f i x
  rw [tsum_eq_single i, sub_add_cancel]
  intro j hji
  rw [hf j x (fun h => Set.disjoint_left.mp (hs hji) h hx), sub_self]

private theorem patchFn_inverse {s : ℕ → Set (E d)}
    (hs : Pairwise (fun i j => Disjoint (s i) (s j)))
    {f h : Maps d} (hf : ∀ i, Supported (s i) (f i))
    (hh : ∀ i, Supported (s i) (h i)) (he : ∀ i x, h i (f i x) = x) :
    Function.LeftInverse (patchFn h) (patchFn f) := by
  intro x
  by_cases hx : ∃ i, x ∈ s i
  · obtain ⟨i,hi⟩ := hx
    rw [patchFn_on hs hf hi, patchFn_on hs hh ((hf i).maps hi), he]
  · have h₀ (i : ℕ) : x ∉ s i := fun hi => hx ⟨i,hi⟩
    rw [patchFn_fixed (f := f) (fun i => hf i x (h₀ i)),
      patchFn_fixed (f := h) (fun i => hh i x (h₀ i))]

private theorem patchFn_jets {w : ℕ → ℝ} (hw : Summable w) {f : Maps d}
    (hf : ∀ i, Critical.Small (d.d+1) 1 (w i) (f i)) :
    ContDiff ℝ (d.d+1 : ℕ) (patchFn f) ∧ Size (patchFn f - id) (d.d+1) (∑' i, w i) := by
  let u (i : ℕ) := (f i : E d → E d) - id
  have hc (i : ℕ) : ContDiff ℝ (d.d+1 : ℕ) (u i) := (hf i).regular.sub contDiff_id
  have hb (k i : ℕ) (x : E d) (hk : (k : ℕ∞) ≤ ((d.d+1 : ℕ) : ℕ∞)) :
      ‖iteratedFDeriv ℝ k (u i) x‖ ≤ w i :=
    (hf i).size x k (by exact_mod_cast hk)
  have hv (k : ℕ) (_hk : (k : ℕ∞) ≤ ((d.d+1 : ℕ) : ℕ∞)) : Summable w := hw
  constructor
  · exact (contDiff_tsum (N := ((d.d+1 : ℕ) : ℕ∞)) (v := fun _ => w) hc hv hb).add contDiff_id
  · rw [patchFn, add_sub_cancel_right]
    intro x k hk
    change ‖iteratedFDeriv ℝ k (fun y => ∑' i, u i y) x‖ ≤ _
    rw [iteratedFDeriv_tsum_apply (k := k) (N := ((d.d+1 : ℕ) : ℕ∞)) (v := fun _ => w)
      hc hv hb (by exact_mod_cast hk) x]
    exact tsum_of_norm_bounded hw.hasSum (fun i => (hf i).size x k hk)

/-- Glue the prescribed permutations on disjoint sets and fix every
other point. Both directions have the stated common summable bound. -/
theorem glue {d : Shape} {s : ℕ → Set (E d)} (hs : Pairwise (fun i j => Disjoint (s i) (s j)))
    (f : ℕ → D d) (hf : ∀ i, Critical.Shift.Supported (s i) (f i))
    {w : ℕ → ℝ} (hw : Summable w)
    (hj : ∀ i, Critical.Small (d.d+1) 1 (w i) (f i))
    (hi : ∀ i, Critical.Small (d.d+1) 1 (w i) (f i)⁻¹) :
    ∃ g : D d, Critical.Small (d.d+1) 1 (∑' i, w i) g ∧
      Critical.Small (d.d+1) 1 (∑' i, w i) g⁻¹ ∧
      (∀ i x, x ∈ s i → g x = f i x) ∧ (∀ x, (∀ i, x ∉ s i) → g x = x) := by
  let h : Maps d := fun i => (f i)⁻¹
  have hh (i : ℕ) : Supported (s i) (h i) := (hf i).inv
  let g : D d := {
    toFun := patchFn f
    invFun := patchFn h
    left_inv := patchFn_inverse hs hf hh (fun i => (f i).symm_apply_apply)
    right_inv := patchFn_inverse hs hh hf (fun i => (f i).apply_symm_apply) }
  have hg : Supported (Metric.closedBall (0 : E d) 1) g :=
    fun x hx => patchFn_fixed (f := f) (fun i => (hj i).supp x hx)
  obtain ⟨hc,hb⟩ := patchFn_jets hw hj
  obtain ⟨hc',hb'⟩ := patchFn_jets (f := h) hw hi
  exact ⟨g, ⟨hg,hc,hc',hb⟩, ⟨hg.inv,hc',hc,hb'⟩,
    fun _ _ hx => patchFn_on hs hf hx,
    fun x hx => patchFn_fixed (f := f) (fun i => hf i x (hx i))⟩

end HTOrbit.M


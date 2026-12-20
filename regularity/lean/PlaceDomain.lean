import PlaceNarrowing
import PlaceSlots

/-!
# The subcomplex fitting all chart windows

The fitting condition concerns the first coordinate alone. The other
coordinates have a common compact bound supplied by the thin simplex.
A strict inner strip is chosen separately at each slot.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid ThinArray AffinePlot Filter Set Metric Real Refinement

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : Weight I} {n : ℕ} {r : I → ℝ}

def strip (E : Type) (c : ℝ) := {z : ℝ × E | |z.1| ≤ c}

def FitsAt (r : I → ℝ) (x : Simplex a ℝ E n) (i : I) :=
  ∃ b : ℝ, 0 < b ∧ b < r i ∧ ∀ t, Fixes (strip E b) ((x.val i).val t)

def Fits (r : I → ℝ) (x : Simplex a ℝ E n) := ∀ i, FitsAt r x i

structure Window (a : Weight I) (r : I → ℝ) : Prop where
  positive : ∀ i, 0 < r i
  cost : Assembly.Rates.Cost a.val (fun i => 1/r i)

lemma plan_window {S : Type} {B : Plan I S} (h : B.Suitable a) : Window a B.radius :=
  ⟨h.positive,by rw [← h.weight]; exact h.clearance⟩

lemma Window.eventually (h : Window a r) (x : Simplex a ℝ E n) :
    ∀ᶠ i in cofinite, FitsAt r x i := by
  obtain ⟨w,hw⟩ := x.property
  obtain ⟨R,hr,hR⟩ := hw.supports
  have he : Assembly.Rates.Rapid a.val (fun i => exp (-w.val i)*R) :=
    w.faster.rapid hr (fun _ => (mul_comm _ _).le)
  filter_upwards [he.fits a.proper (fun _ => by positivity) h.positive h.cost] with i hi
  refine ⟨(exp (-w.val i)*R + r i)/2,by have := h.positive i; positivity,
    by linarith,fun t => fixes_le (hR i t) ?_⟩
  intro z hz
  have e : |z.1| ≤ exp (-w.val i)*R := by
    rw [← Real.norm_eq_abs]; exact mem_closedBall_zero_iff.mp hz.1
  change |z.1| ≤ _
  linarith

lemma Fits.mask {x : Simplex a ℝ E n} (h : Fits r x) (U : Set I) : Fits r (Simplex.mask U x) := by
  intro i
  obtain ⟨b,hb,hr,hs⟩ := h i
  refine ⟨b,hb,hr,?_⟩
  by_cases hi : i ∈ U
  · rw [Simplex.mask_mem hi];exact hs
  · rw [Simplex.mask_out hi]
    intro t
    rw [constant_value]
    exact fun _ _ => rfl

lemma Fits.base (h : ∀ i, 0 < r i) : Fits r (Simplex.base : Simplex a ℝ E n) := by
  intro i
  refine ⟨r i/2,half_pos (h i),half_lt_self (h i),?_⟩
  intro t
  change Fixes _ (Plot.constant.val t)
  rw [constant_value]
  exact fun _ _ => rfl

variable [FiniteDimensional ℝ E]

lemma Fits.pull {x : Simplex a ℝ E n} (h : Fits r x) {m : ℕ} (v : Fin (m+1) → Point n) :
    Fits r (x.pull v) := by
  intro i
  obtain ⟨b,hb,hr,hs⟩ := h i
  refine ⟨b,hb,hr,?_⟩
  intro t
  change Fixes _ (((x.val i).pull v).val t)
  rw [Plot.pull_apply]
  exact (hs _).mul (hs _).inv

def region (a : Weight I) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (r : I → ℝ) :
    Assembly.Domain (family a ℝ E).complex where
  fit n := AddSubgroup.closure {z | ∃ x : (family a ℝ E).obj n, Fits r x ∧ z = Model.red x}
  small n := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨x,_,rfl⟩
    exact Model.red_mem x
  down n z hz := by
    apply map_of_span _ hz
    rintro _ ⟨x,hx,rfl⟩
    change (family a ℝ E).d (Model.red x) ∈ _
    rw [Model.d_red]
    apply AddSubgroup.sum_mem
    intro i _
    refine AddSubgroup.zsmul_mem _ ?_ _
    exact AddSubgroup.subset_closure ⟨_,hx.pull (corner ∘ i.succAbove),rfl⟩

lemma region_masks (a : Weight I) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (r : I → ℝ) :
    (region a E r).Respects (masks a ℝ E) := by
  intro U n z hz
  apply map_of_span _ hz
  rintro _ ⟨x,hx,rfl⟩
  change (mask a ℝ E U).linear (Model.red x) ∈ _
  rw [Model.Map.linear_red]
  exact AddSubgroup.subset_closure ⟨_,hx.mask U,rfl⟩

end HaefligerThurston.Placement.Linear

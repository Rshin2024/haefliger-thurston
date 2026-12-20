import SlitCellSeams

/-!
# Smooth slit comparison with finitely many disconnected cells

The actual region consists of one ball and a finite list of strips
per cell, intersected with the cell away from its faces. The same
positive margin also works for the seam tests.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Cells
open Rapid Set Filter Real AffinePlot Placement.Linear Tail
open ThinArray.Sheet (E slab)

variable {I D J P K Q H O : Type} [Fintype J] [DecidableEq J] [Fintype K]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {a : Weight I} {L : I → J → ℝ} {n p : ℕ} (R : Cells I K J)
  (B : H → Coordinates I (E D J P) (ℝ × Q)) (j : H)

def Centered := ∀ k i h, ((B h).e i (R.centerAt D P k i)).1 = 0

omit [Fintype K] [DecidableEq J] in
lemma margin_iff (k : K) (i : I) (z : E D J P) (t r : ℝ) (hr : 0 ≤ r) :
    z - R.centerAt D P k i ∈ (R.room D P k).data.allows i t r ↔
      ∀ l, |z.2.1 l - R.center k i l| ≤ margin r * R.width k i l := by
  refine ⟨fun h l => R.clearance h l,?_⟩
  intro h
  apply ((R.test D P k).band_iff ..).mpr
  have hm : 0 ≤ margin r := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hr))
  apply (pi_norm_le_iff_of_nonneg hm).mpr
  intro l
  change ‖(z.2.1 l - R.center k i l) / R.width k i l‖ ≤ _
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (R.width_pos _ _ _),div_le_iff₀ (R.width_pos _ _ _)]
  exact h _

omit [DecidableEq J] [FiniteDimensional ℝ Q] in
lemma zone_iff (hc : R.Centered B) (s : Finset H) (w : Witness a)
    (r : ℝ) (hr : 0 ≤ r) (i : I) (z : E D J P) :
    z ∈ ((R.layers B j a).patch s).area.zone w r i ↔
      ∃ k, ‖z - R.centerAt D P k i‖ ≤ r ∧
        (∀ l, |z.2.1 l - R.center k i l| ≤ margin r * R.width k i l) ∧
        (‖((B j).e i z).1‖ ≤ exp (-w.val i)*r ∨
          ∃ l ∈ s, ‖((B l).e i z).1‖ ≤ exp (-w.val i)*r) := by
  rw [layers,Layers.total_zone]
  apply exists_congr
  intro k
  rw [R.block_zone B j k s w r i z]
  dsimp only
  simp only [R.margin_iff k i z _ r hr,map_sub,Prod.fst_sub,hc k i,sub_zero]

omit [FiniteDimensional ℝ Q] in
theorem within (a : Weight I) (L : I → J → ℝ) :
    (R.layers B j a).Within (R.model a D P L) :=
  fun s => (R.clear B j (R.guards D P L) a s).mark_le

def compactTest (a : Weight I) (L : I → J → ℝ) :=
  ((R.layers B j a).relative (R.model a D P L)).union

def selectedTest (a : Weight I) (L : I → J → ℝ) (f : O → J) :=
  ((R.layers B j a).selected (R.model a D P L)
    (fun k i => slab D P (f k) (L i (f k)))).union

def includeCompact (a : Weight I) (L : I → J → ℝ) :=
  (R.layers B j a).inclusion (R.model a D P L) (R.within B j a L)

def insertFirst (a : Weight I) (L : I → J → ℝ) :=
  (R.layers B j a).first (R.model a D P L) (R.within B j a L)

theorem smooth_comparison (a : Weight I) (L : I → J → ℝ)
    (hp : 0 < p) (low : Family.Low I Q p) (hn : n+1 ≤ p) :
    Function.Bijective ((R.includeCompact B j a L).map (n+1)) :=
  Layers.comparison _ _ _ (R.resolve B j a hp low) hp hn

theorem smooth_single (a : Weight I) (L : I → J → ℝ) (low : Family.Low I Q (p+1)) :
    Function.Bijective ((R.insertFirst B j a L).map (p+1)) :=
  Layers.first_bijective _ _ _ (R.resolve B j a (Nat.succ_pos _) low)

theorem smooth_lower (a : Weight I) (L : I → J → ℝ)
    (hp : 0 < p) (low : Family.Low I Q p) (hn : n < p) :
    Subsingleton ((R.compactTest B j a L).C.H n) :=
  Layers.lower _ _ (R.within B j a L) (R.resolve B j a hp low) hp hn

theorem smooth_selected (h : R.Bounded) (hL : ∀ i l, 1 ≤ L i l) (a : Weight I)
    (f : O → J) (k : O) (hp : 0 < p) (low : Family.Low I Q p) (hn : n ≤ p) :
    Subsingleton ((R.selectedTest B j a L f).C.H n) :=
  Layers.selected_zero _ _ (R.within B j a L) (R.resolve B j a hp low)
    (R.inside B j (R.contained h D P hL f) a) k hp hn

theorem smooth_comparison_two (a : Weight I) (L : I → J → ℝ) :
    Function.Bijective ((R.includeCompact B j a L).map 2) :=
  R.smooth_comparison B j a L (by decide : 0 < 2) (fun b => ThinArray.below_two b _ _) le_rfl

theorem smooth_single_two (a : Weight I) (L : I → J → ℝ) :
    Function.Bijective ((R.insertFirst B j a L).map 2) :=
  R.smooth_single B j a L (fun b => ThinArray.below_two b _ _)

theorem smooth_selected_two (h : R.Bounded) (hL : ∀ i l, 1 ≤ L i l) (a : Weight I)
    (f : O → J) (k : O) (hn : n ≤ 2) : Subsingleton ((R.selectedTest B j a L f).C.H n) :=
  R.smooth_selected B j h hL a f k (by decide : 0 < 2)
    (fun b => ThinArray.below_two b _ _) hn

end HaefligerThurston.ThinArray.Slit.Cells

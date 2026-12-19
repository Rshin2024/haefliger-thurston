import SlitWholeSheet

/-!
# Smooth finite-list vertical comparison in a reserved rectangular cell
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Reserved
open Rapid Filter Real Set AffinePlot Placement.Linear
open ThinArray.Sheet (E cuts slab Background Exterior)

variable {I D J P Q H K : Type} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {a : Weight I} {L : I → J → ℝ} {n p : ℕ}
  (B : H → Coordinates I (E D J P) (ℝ × Q)) (j : H) (hL : ∀ i j, 1 ≤ L i j)

def compactTest (a : Weight I) (L : I → J → ℝ) :=
  (Uniform.relative B (room I D J P) j (model a D P L)).union

def selectedTest (a : Weight I) (L : I → J → ℝ) (f : K → J) :=
  (Uniform.selected B (room I D J P) j (model a D P L)
    (fun k i => slab D P (f k) (L i (f k)))).union

def includeCompact (hL : ∀ i j, 1 ≤ L i j) (a : Weight I) :=
  Uniform.inclusion B (room I D J P) j (model a D P L) (guarded D P hL a).mark_le

def insertFirst (hL : ∀ i j, 1 ≤ L i j) (a : Weight I) :=
  Uniform.anchor B (room I D J P) j (model a D P L) (guarded D P hL a).mark_le

theorem smooth_comparison (a : Weight I) (hp : 0 < p) (low : Family.Low I Q p) (hn : n+1 ≤ p) :
    Function.Bijective ((includeCompact B j hL a).map (n+1)) :=
  Uniform.comparison _ _ _ _ _ hp low hn

theorem smooth_single (a : Weight I) (low : Family.Low I Q (p+1)) :
    Function.Bijective ((insertFirst B j hL a).map (p+1)) :=
  Uniform.single_bijective _ _ _ _ _ low

include hL in
theorem smooth_lower (a : Weight I) (hp : 0 < p) (low : Family.Low I Q p) (hn : n < p) :
    Subsingleton ((compactTest B j a L).C.H n) :=
  Uniform.relative_lower B (room I D J P) j (model a D P L)
    (guarded D P hL a).mark_le hp low hn

include hL in
theorem smooth_selected (a : Weight I) (f : K → J) (k : K)
    (hp : 0 < p) (low : Family.Low I Q p) (hn : n ≤ p) :
    Subsingleton ((selectedTest B j a L f).C.H n) :=
  Uniform.selected_zero B (room I D J P) j (model a D P L)
    (guarded D P hL a).mark_le (inside D P hL a f) k hp low hn

theorem smooth_comparison_two (a : Weight I) :
    Function.Bijective ((includeCompact B j hL a).map 2) :=
  smooth_comparison B j hL a (by decide : 0 < 2) (fun b => ThinArray.below_two b _ _) le_rfl

theorem smooth_single_two (a : Weight I) : Function.Bijective ((insertFirst B j hL a).map 2) :=
  smooth_single B j hL a (fun b => ThinArray.below_two b _ _)

include hL in
theorem smooth_selected_two (a : Weight I) (f : K → J) (k : K) (hn : n ≤ 2) :
    Subsingleton ((selectedTest B j a L f).C.H n) :=
  smooth_selected B j hL a f k (by decide : 0 < 2) (fun b => ThinArray.below_two b _ _) hn

end HaefligerThurston.ThinArray.Slit.Reserved

import WidthTestRegion
import JetSupports

/-!
# The comparison on universal smooth jet polynomials

The width parameter runs through (0,1]. At level s supports have
radius 1+sβ, using the coefficient growth condition of WidthBounds.
The homology theorem is over ℚ on the two genuine quotients.
-/
noncomputable section
namespace HaefligerThurston.Width
open HaefligerThurston.Jets HaefligerThurston.Sharp

def system (ι : Type) [Fintype ι] [DecidableEq ι] : Supports ι (Ring ι) where
  B := chart ι
  I := ideal ι
  initial := testIdeal ι
  stable := stable ι
  test := test_stable ι
  link := plateau ι
  first := firstPlateau ι
  bump := witness ι
  inside := witness_mem
  nonzero := witness_square

/-- J labels scalar jet families. For j vector fields take J = Fin j × ι. -/
theorem sharp_jets (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι] (J : Type)
    {s t : ℝ} (hs : 0 ≤ s) (h : s<t) {b d M N : ℕ}
    (hd : b ≤ d) (hMN : M ≤ N) :
    Sharp.transition ((system ι).inclusion J hs h) hd hMN = 0 ↔
      M ≤ d ∨ (2*b ≤ d ∧ M+b ≤ max N (2*d)) :=
  (system ι).exact_window J hs h hd hMN

/-- The precise arity-two, stage-one-to-stage-two comparison used
when lifting the multiplicative defect. -/
theorem word_input (ι : Type) [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    {s t : ℝ} (hs : 0 ≤ s) (h : s<t) (N : ℕ) :
    Sharp.transition ((system ι).inclusion (Fin 2 × ι) hs h)
      (show 1 ≤ (2:ℕ) by decide) (show N ≤ N+1 by omega) = 0 :=
  (sharp_jets ι (Fin 2 × ι) hs h (b:=1) (d:=2) (M:=N) (N:=N+1) (by decide) (by omega)).mpr (by omega)

end HaefligerThurston.Width

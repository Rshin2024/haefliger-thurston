import FinishStart

/-! The integral class on the prescribed tail is zero. This
is the simultaneous analogue of the one-row calculation. -/
noncomputable section
namespace HaefligerThurston.Finish
open Fourier Fourier.Tower Paths
open Smooth ThinArray
open Placement.Linear (slots family ordinary linearMap axis evaluate Below Relabel)
open Placement.Linear.Initial (homothety Stage)
open scoped Classical Diagram
variable {ι D H : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q ℕ}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a ℕ)
  {α β γ : Weight ℕ} (T : Stage α β γ)
  (e : ((ℝ × D) × H) ≃L[ℝ] Space ι)

open Paths.Array (shift stage initial)
open Assembly.Rates (Dominates)
variable (N : ℕ) (c : ∀ i, L.ρ (Tower.start (B.outer i))=T.level (i+N))

variable (x : (family γ (ℝ × D) H).complex.cycles (n+1))

variable (P : ∀ U : Type, Receipt.Prior ι U (D × H) (n+1))
    (g : B.Good r) (hr : 0<r) (v : Q.d=n+1)
    (low : Below (D × H) (n+1)) (high : ∀ u : Weight ℕ, Lower u (ℝ × D) H (n+1))

include P g hr v in
theorem start_zero (l : Matches B T e N x) :
    (retained B T N c).scales.rows.simultaneousValue
      (w:=(retained B T N c).scales.L) rfl low
      ((slots (scale B T N c).rootWeight ℝ (D × H)).Q.cls (n+1) (startValue B T N c x))=0 := by
  let S := scale B T N c
  let A := retained B T N c
  have k : A.scales.L.val = S.L₀ := rfl
  have d : Dominates S.D S.L₀ := A.scales.fast
  have f := S.simultaneous_balanced (w:=A.scales.L) low k d
  have b := S.root_zero P (reference e) g hr v (startValue B T N c x) (start_match B T e N c x l) f
  exact (A.scales.rows.simultaneous_natural (w:=A.scales.L)
    (parallel_root B T N c) rfl k A.scales.fast low _).symm.trans b

include c P g hr v low high in
theorem tail_zero (y : (family γ (ℝ × D) H).complex.cycles (n+1))
    (z : (family β (ℝ × D) H).complex.cycles (n+1)) (l : Matches B T e N (Root.bandCycle y))
    (he : (slots γ (ℝ × D) H).eval y.val=(slots β (ℝ × D) H).eval z.val) :
    (Paths.Array.restrict β (ℝ × D) H N).chain.map (n+1)
      ((family β (ℝ × D) H).complex.cls (n+1) z)=0 := by
  have k := Paths.Array.initial_recover T N _ (stronger B T N c) (faster B T N c)
    low high (Root.bandCycle y) y z (Root.band_class y) he
  exact k.symm.trans (start_zero B T e N c (Root.bandCycle y) P g hr v low l)

end HaefligerThurston.Finish

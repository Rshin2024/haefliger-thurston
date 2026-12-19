import FinishZero

/-! From an arbitrary simultaneous cycle to a vanishing tail class. -/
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

variable (d : n+1 ≤ Fintype.card ι)
    (P : Paths.Array.Prior (n+1))
    (y : (family γ (ℝ × D) H).complex.cycles (n+1))
    (z : (family β (ℝ × D) H).complex.cycles (n+1))

include e T d P in
theorem thin (he : (slots γ (ℝ × D) H).eval y.val=(slots β (ℝ × D) H).eval z.val) :
    ∃ N, (Paths.Array.restrict β (ℝ × D) H N).chain.map (n+1)
      ((family β (ℝ × D) H).complex.cls (n+1) z)=0 := by
  obtain ⟨w⟩ := Light.Samples.cycle_input T e y
  obtain ⟨q,k,p,R,m,j,A,v,_,g,u⟩ := Root.placed y w d 1 1 zero_lt_one
  let N := j+k+w.r
  have ix (i : ℕ) : i+N=i+j+k+w.r := by unfold N;omega
  have c : ∀ i, p.levels.ρ (Tower.start (A.outer i)) = T.level (i+N) := by
    intro i
    rw [ix];exact (u i).2.2.1
  have l : Matches A T w.e N (Root.bandCycle y) := by
    intro i
    rw [ix];exact (u i).2.2.2
  have f : n+1 ≤ Module.finrank ℝ (Space ι) := by rw [finrank_euclideanSpace];exact d
  have f₁ := f.trans_eq (reference w.e).toLinearEquiv.finrank_eq
  have f₂ := f.trans_eq w.e.toLinearEquiv.finrank_eq.symm
  exact ⟨N,tail_zero A T w.e N c (P.receipt (reference w.e) d) g zero_lt_one v
    (P.below f₁) (P.thin f₂) y z l he⟩

end HaefligerThurston.Finish

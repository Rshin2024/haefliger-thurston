import FinishChart

/-! The station weight on the retained tail can be used in the
initial comparison without changing the charts. -/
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

def scale := B.initialScale T (shift N) (shift N).injective.tendsto_cofinite c

lemma stronger (i : ℕ) :
    α.val (i+N) ≤ (scale B T N c).rootWeight.val i :=
  (scale B T N c).bound (B.root i)

lemma faster : Dominates (fun i => (T.level (i+N):ℝ)) (scale B T N c).rootWeight.val := by
  intro M hM
  filter_upwards [B.root_inj.tendsto_cofinite.eventually ((scale B T N c).dominates M hM)]
    with i h
  rw [←c]
  have k : B.packet.low (B.root i) ≤ (L.ρ (Tower.start (B.outer i)):ℝ) := by
    apply (B.packet.low_le _).trans
    change (L.ρ (B.outer i,B.stage (B.root i)):ℝ) ≤ _
    rw [B.root_stage]
    exact le_rfl
  exact h.trans k

def retained := stage T N (scale B T N c).rootWeight (stronger B T N c) (faster B T N c)

lemma parallel_root :
    (scale B T N c).rootSend.Parallel (retained B T N c).scales.rows.defaultPlan
      (scale B T N c).stations.defaultPlan :=
  ⟨fun _ => rfl,rfl,rfl⟩

end HaefligerThurston.Finish

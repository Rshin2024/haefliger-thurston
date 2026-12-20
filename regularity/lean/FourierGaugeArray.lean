import FourierGaugeResult
/-!
# Uniform joint estimates give actual rapid displacement extensions
-/
noncomputable section
namespace HaefligerThurston.Fourier.Gauge
open Rapid AffinePlot AffinePlot.Sheets Smooth Prefix Prefix.Torus Prefix.Phase
open scoped Topology ContDiff NNReal Classical

variable {ι X Y : Type} [Fintype ι] {n m k j r K : ℕ}
  {a b c d ε : ℝ} {A B : ℕ → ℝ} {g h f v : Lifts ι}
  {S : Set (Space ι)} {R T : Rates} {γ : Setup ι} {p q u v' : Actual ι}

open Tower
variable {J : Type} [DecidableEq ι] [Nonempty ι]
  {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
  {z : Row J} {τ : Trace Q J}

open Filter
variable {I : Type} {a : ThinArray.Weight I} {w : ThinArray.Witness a}
    {σ : I→Row J} {x : I→Point m→Space ι→Space ι}

theorem extend (h : Assembly.Rates.Dominates (τ.family.T ∘ σ) w.val)
    (b : ∀ r, 0≤B r) (e : ∀ i, Extension (shrink τ (σ i)) B (x i)) :
    ThinArray.Extension w x := by
  choose U hU bU a using e
  refine ⟨U,⟨hU,fun r => ?_⟩,Eventually.of_forall a⟩
  refine ⟨fun i => shrink τ (σ i) * B r,?_,fun i => bU i r⟩
  intro M hm
  apply Assembly.Rates.eventual (b r)
  filter_upwards [h (10*M) (by positivity)] with i hi
  change 10*M*w.val i ≤ τ.family.T (σ i) at hi
  rw [mul_comm,shrink]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (b r)

theorem smooth_arrays (h : Assembly.Rates.Dominates (τ.family.T ∘ σ) w.val)
    {X : I → Type} {F : ∀ i, Plots ι (X i)} {S : I → Set (Space ι)}
    {v : ∀ i, Fin (m+1)→X i} {g : I→Point m→Lifts ι}
    (u : ∀ i, Realizes (F i) (v i) (S i) (final τ) (shrink τ (σ i)) (g i)) :
    ThinArray.Extension w (fun i t => action (g i t)-action (g i (corner 0))) ∧
    ThinArray.Extension w (fun i t => AffinePlot.Sheets.displacement (g i t*(g i (corner 0))⁻¹)) ∧
    ThinArray.CostField w (fun i => AffinePlot.Sheets.displacement (g i (corner 0))) ∧
    ThinArray.CostField w (fun i => AffinePlot.Sheets.displacement (g i (corner 0))⁻¹) := by
  refine ⟨extend h ((final τ).ja _) (fun i => (u i).variation),
    extend h (norm_nn _ _ _) (fun i => (u i).normalized),
    ⟨fun _ => (regular _).smooth,fun r => ?_⟩,
    ⟨fun _ => (regular _).smooth,fun r => ?_⟩⟩
  · exact ⟨_,Rapid.Moderate.const w.val ((final τ).ha r),
      fun i => (Tame.size _ _).mono le_rfl ((u i).forward _ r)⟩
  · exact ⟨_,Rapid.Moderate.const w.val (reverse_nn ι (final τ) r),
      fun i => (Tame.size _ _).mono le_rfl ((u i).reverse _ r)⟩

theorem charts (h : Assembly.Rates.Dominates (τ.family.T ∘ σ) w.val)
    {X : I → Type} {F : ∀ i, Plots ι (X i)} {S : I → Set (Space ι)}
    (z : ∀ i, (controlled τ (σ i) (S i)).ok (Diagram.diagramRate Q.p) (F i))
    (v : ∀ i, Fin (m+1)→X i) :
    ∃ g : I→Point m→Lifts ι,
      (∀ i, Realizes (F i) (v i) (S i) (final τ) (shrink τ (σ i)) (g i)) ∧
      ThinArray.Extension w (fun i t => action (g i t)-action (g i (corner 0))) ∧
      ThinArray.Extension w (fun i t => AffinePlot.Sheets.displacement (g i t*(g i (corner 0))⁻¹)) ∧
      ThinArray.CostField w (fun i => AffinePlot.Sheets.displacement (g i (corner 0))) ∧
      ThinArray.CostField w (fun i => AffinePlot.Sheets.displacement (g i (corner 0))⁻¹) := by
  choose g u using fun i => read (z i) (v i)
  exact ⟨_,u,smooth_arrays h u⟩

end HaefligerThurston.Fourier.Gauge

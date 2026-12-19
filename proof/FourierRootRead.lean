import FourierRootVertices
/-!
# Reading the expanded finite set of vertices and recovering the affine value at every late slot
-/
noncomputable section
namespace HaefligerThurston.Fourier.Root
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open AffinePlot.Stairs
open scoped Classical Topology ContDiff RealInnerProductSpace Diagram
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tower.Light (inclusion)
variable {ι I J : Type} [Fintype ι] {n r m k b p : ℕ}
    {A W T δ : ℝ}

open ThinArray
open Placement.Linear (ordinary linearMap slots family changed readSlots)
open Placement.Linear.Model (gen red)
open Tower.Light.Samples
variable {D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {α β γ : Weight ℕ} {x : ThinArray.Chains γ D P n}
  {e : (D×P) ≃L[ℝ] Space ι}

theorem column (e : (D×P) ≃L[ℝ] Space ι) (x : ThinArray.Chains γ D P n) (hn : 0<n) :
    ∀ᶠ i in atTop, ∀ L : Space ι≃L[ℝ]Space ι,
      readAt L (lift n (Tail.Bar.push (chart e γ i) (Tail.Bar.proj _ (raw x i)))) =
      readAt L ((linearMap (expand e γ i)).linear
        ((slots γ D P).eval (model (ThinArray.straighten n x)) i)) := by
  filter_upwards [(eventually_all_finset x.support).mpr (fun v _ => vertex e v hn)]
    with i h
  intro L
  have u : x=∑ v∈x.support, x v • generator v := by
    simp only [ThinArray.generator,Finsupp.smul_single,smul_eq_mul,mul_one]
    exact x.sum_single.symm
  conv_rhs => rw [u]
  simp only [Tower.Light.Samples.raw,model,map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro v hv
  exact congrArg (x v • ·) (h v hv L)

lemma chop_at (s : Finset ℕ) (x : ThinArray.Chains γ D P n) {i : ℕ} (e : i∉s) :
    (slots γ D P).eval (model (ThinArray.chop s n x)) i =
      (slots γ D P).eval (model x) i := by
  have u : x=∑ v∈x.support, x v • generator v := by
    simp only [ThinArray.generator,Finsupp.smul_single,smul_eq_mul,mul_one]
    exact x.sum_single.symm
  rw [u]
  simp only [model,map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply]
  apply Finset.sum_congr rfl
  intro v _
  apply congrArg (x v • ·)
  change (slots γ D P).eval (model (ThinArray.chop s n (generator v))) i=
    (slots γ D P).eval (model (generator v)) i
  rw [chop_generator,model_generator,model_generator]
  change (Placement.Linear.evaluate γ D P i).linear (red (M:=family γ D P) _) =
    (Placement.Linear.evaluate γ D P i).linear (red (M:=family γ D P) v)
  rw [Placement.Linear.Model.Map.linear_red,Placement.Linear.Model.Map.linear_red]
  exact congrArg (red (M:=ordinary (D×P))) (Simplex.mask_mem e v)

lemma eventually_at {y : ThinArray.Chains γ D P n} (h : remainder n x=remainder n y) :
    ∀ᶠ i in atTop, (slots γ D P).eval (model x) i=(slots γ D P).eval (model y) i := by
  obtain ⟨s,e⟩ := (remainder_eq.mp h).exists
  rw [←Nat.cofinite_eq_atTop]
  filter_upwards [s.finite_toSet.compl_mem_cofinite] with i k
  rw [←chop_at s x k,e,chop_at s y k]


end HaefligerThurston.Fourier.Root

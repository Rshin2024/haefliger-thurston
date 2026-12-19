import FourierVerticalAtlas
/-!
# Finite-slot validity of the constant background factor
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

open FiniteSlot
variable {f g : FinPlot ι n} {X Y Z : Stage ι I}

namespace Actor
variable {v : Fin (m+1)→Point r} {w : Fin (m+1)→Point n}
    (u : Actor a X Y r) (i : I)

def baseMap (i : I) := u.g i (AffinePlot.last r) * (u.L i).symm.toEquiv

lemma base_shift {n : ℕ} :
    Bounded (FiniteSlot.shift (fun _ : Param n => u.baseMap i)) := by
  let f := offsetAt u.L u.g i
  have e : Bounded f := Bounded.of_size (u.regular.direct.1 i) (by
    intro j;obtain ⟨C,c⟩ := u.regular.direct.2 j;exact ⟨C,c i⟩)
  let D := (u.L i).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.snd ℝ (Param n) (Space ι))
  have h : FiniteSlot.shift (fun _ : Param n => u.baseMap i) = f ∘ D := by
    funext z
    change _ = u.g i (AffinePlot.last r) ((u.L i).symm z.2) - u.L i ((u.L i).symm z.2)
    rw [ContinuousLinearEquiv.apply_symm_apply];rfl
  rw [h]
  exact e.pre D

lemma base_inverse {n : ℕ} :
    Bounded (FiniteSlot.shift (fun _ : Param n => (u.baseMap i)⁻¹)) := by
  let f := inverseAt u.L u.g i
  have e : Bounded f := Bounded.of_size (u.regular.reverse.1 i) (by
    intro j;obtain ⟨C,c⟩ := u.regular.reverse.2 j;exact ⟨C,c i⟩)
  let D := ContinuousLinearMap.snd ℝ (Param n) (Space ι)
  have h : FiniteSlot.shift (fun _ : Param n => (u.baseMap i)⁻¹) =
      (u.L i).toContinuousLinearMap ∘ (f ∘ D) := by
    funext z
    change _ = u.L i ((u.g i (AffinePlot.last r)).symm z.2-(u.L i).symm z.2)
    rw [map_sub,ContinuousLinearEquiv.apply_symm_apply];rfl
  rw [h]
  exact (e.pre D).post _

lemma base_valid (n : ℕ) : Valid (fun _ : Point n => u.baseMap i) :=
  ⟨_,⟨u.base_shift i,u.base_inverse i⟩,fun _ => rfl⟩

lemma fixed_continuous : Continuous (u.g i (AffinePlot.last r)) := by
  have b := (u.base_valid i 0).smooth (AffinePlot.last 0)
  have e : ⇑(u.g i (AffinePlot.last r))=(u.baseMap i) ∘ u.L i :=
    funext fun z => congrArg (u.g i _) ((u.L i).symm_apply_apply z).symm
  rw [e]
  exact b.continuous.comp (u.L i).continuous

lemma varying : Continuous (fun p : Point r × Space ι => u.g i p.1 p.2) := by
  let f (p : Point r × Space ι) := (p.1,u.g i (AffinePlot.last r) p.2)
  have c : Continuous f := continuous_fst.prodMk ((u.fixed_continuous i).comp continuous_snd)
  have h : (fun p : Point r × Space ι => u.g i p.1 p.2)=(fun p => relative u.g i p.1 p.2) ∘ f :=
    funext fun z => congrArg (u.g i _) ((u.g i _).symm_apply_apply z.2).symm
  rw [h]
  exact (u.regular.valid i).continuous.comp c

lemma varying_symm : Continuous (fun p : Point r × Space ι => (u.g i p.1).symm p.2) := by
  have b := (u.base_valid i 0).inv.smooth (AffinePlot.last 0)
  have e : ⇑(u.g i (AffinePlot.last r)).symm=(u.L i).symm ∘ (u.baseMap i).symm :=
    funext fun z => ((u.L i).symm_apply_apply ((u.g i _).symm z)).symm
  have d : Continuous (u.g i (AffinePlot.last r)).symm := by
    rw [e];exact (u.L i).symm.continuous.comp b.continuous
  have h : (fun p : Point r × Space ι => (u.g i p.1).symm p.2)=(u.g i (AffinePlot.last r)).symm ∘
      (fun p => (relative u.g i p.1).symm p.2) :=
    funext fun z => ((u.g i (AffinePlot.last r)).symm_apply_apply ((u.g i z.1).symm z.2)).symm
  rw [h]
  exact d.comp (u.regular.valid i).inv.continuous

end Actor

end HaefligerThurston.Fourier.Vertical

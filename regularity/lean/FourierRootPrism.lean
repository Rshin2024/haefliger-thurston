import FourierRootRead
/-!
# A genuine simultaneous cycle agreeing with straightened representatives on a common tail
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

open Placement.Linear.Model (insert_bd insert_extract clean_d clean_grade insert_block clean_block)
variable (z : (family γ D P).complex.cycles (n+1))

def data (z : (family γ D P).complex.cycles n) : ThinArray.Chains γ D P n :=
  (family γ D P).extract n z.val

lemma data_closed : ThinArray.boundary n (data z)=0 := by
  let M := family γ D P
  have e : M.d z.val=0 := z.property.2
  change M.bd n (M.extract (n+1) z.val)=0
  apply M.insert_injective n
  rw [insert_bd,insert_extract (M.grade_le _ z.property.1),e,map_zero]

lemma data_model (z : (family γ D P).complex.cycles n) : model (data z)=z.val := by
  let M := family γ D P
  have e : z.val∈M.grade n := z.property.1
  exact (congrArg M.clean (insert_extract (M.grade_le _ e))).trans (clean_grade e)

lemma model_boundary (x : ThinArray.Chains γ D P (n+1)) :
    model (ThinArray.boundary n x)=(family γ D P).d (model x) := by
  let M := family γ D P
  change M.clean (M.insert n (M.bd n x))=M.d (M.clean (M.insert _ x))
  rw [insert_bd,clean_d]

def bandCycle (z : (family γ D P).complex.cycles n) : (family γ D P).complex.cycles n :=
  let M := family γ D P
  let v := model (ThinArray.prism n (data z))
  ⟨z.val+M.d v,(M.complex.cycles n).add_mem z.property
    (M.complex.bounds_le n ⟨v,clean_block (insert_block _),rfl⟩)⟩

lemma band_formula (z : (family γ D P).complex.cycles n) :
    (bandCycle z).val = model (ThinArray.boundary n (ThinArray.prism n (data z))+data z) := by
  rw [show (bandCycle z).val=z.val+(family γ D P).d (model (ThinArray.prism n (data z))) from rfl,
    ←model_boundary,←data_model z]
  unfold model
  rw [map_add,map_add,add_comm]

lemma band_class (z : (family γ D P).complex.cycles n) :
    (family γ D P).complex.cls n (bandCycle z)=(family γ D P).complex.cls n z := by
  apply ((family γ D P).complex.cls_eq ..).mpr
  let v := model (ThinArray.prism n (data z))
  exact ⟨v,clean_block (insert_block _),(add_sub_cancel_left z.val _).symm⟩

lemma band_late : ∀ᶠ i in atTop, (slots γ D P).eval (bandCycle z).val i =
    (slots γ D P).eval (model (ThinArray.straighten (n+1) (data z))) i := by
  have h := ThinArray.prism_boundary (data z)
  rw [data_closed,map_zero,add_zero,map_sub] at h
  rw [band_formula]
  apply eventually_at
  rw [map_add,h,sub_add_cancel]

theorem vertex_value (e : (D×P)≃L[ℝ]Space ι) :
    ∀ᶠ i in atTop, ∀ L : Space ι≃L[ℝ]Space ι,
      readAt L (lift (n+1) (Tail.Bar.push (chart e γ i) (Tail.Bar.proj _ (raw (data z) i)))) =
      readAt L ((linearMap (expand e γ i)).linear ((slots γ D P).eval (bandCycle z).val i)) := by
  filter_upwards [column e (data z) (Nat.succ_pos n),band_late z] with i u t
  intro L
  rw [t,u]


end HaefligerThurston.Fourier.Root

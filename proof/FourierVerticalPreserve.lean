import FourierVerticalImage
import FullSlotStage
/-!
# Preserving the full compact observation, including marked pairs with noncompact background
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

variable {X Y Z : Stage ι I} {F G : Map ι I n} {W : Witness a}

open FiniteSlot
variable [DecidableEq ι] [Nonempty ι] {x y : X.Entry a n}

variable {T : ℝ} {d₀ : X.allowed} {s : Finset X.allowed}

namespace Actor
variable (u : Actor a X Y r)

lemma readout (x : X.Entry a n) (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point n) :
    ∀ᶠ i in cofinite, ∀ t z, ((u.act x v w).slot i).val t z =
      u.g i (bary v t)
        (((x.pull w).slot i).val t (u.probe i (v (Fin.last m)) z)-
          u.probe i (v (Fin.last m)) z+(u.g i (v (Fin.last m))).symm z) := by
  filter_upwards [u.equation (x.pull w)] with i h
  intro t z
  change (u.applyTo i v (u.revised (x.pull w) i)).val t z=_
  rw [apply_value]
  let p := (u.g i (v (Fin.last m))).symm z
  exact congrArg (u.g i (bary v t)) (sub_eq_iff_eq_add.mp (h t p))

theorem act_narrow (e : Narrow d₀ s x y)
    (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point n) :
    Narrow (u.link.extend d₀) (s.image u.link.extend) (u.act x v w) (u.act y v w) := by
  obtain ⟨W,T,δ,b,d,h⟩ := (e.pull w).give
  obtain ⟨V,B,hB,f⟩ := u.image W b d
  apply Narrow.receive (W:=V) hB d
  filter_upwards [h,f,u.readout x v w,u.readout y v w] with i a q g l
  intro t z k
  let p := v (Fin.last m)
  have r : ((x.pull w).slot i).val t (u.probe i p z) ≠ ((y.pull w).slot i).val t (u.probe i p z) :=
    fun b => k (by rw [g t z,l t z,b])
  have c := q _ _ _ p (a t _ r)
  rwa [forward_probe] at c

theorem compact (e : (X.full a).tests.compact.same x y)
    (v : Fin (m+1)→Point r) (w : Fin (m+1)→Point n) :
    (Y.full a).tests.compact.same (u.act x v w) (u.act y v w) := by
  have h : ∃ s, Narrow X.chosen s x y := e.1
  obtain ⟨s,k⟩ := h
  have q := u.act_narrow k v w
  refine ⟨?_,fun i => u.execute_marked i (x.allowed i) (y.allowed i) (e.2 i) v w⟩
  exact ⟨_,Rect.across (FiniteSlot.Layers.add_direction Y.centered (u.link.extend X.chosen)
    Y.chosen (s.image u.link.extend) a) q⟩

lemma act_base (u : Actor a X Y 0) (v : Fin (m+1)→Point 0)
    (w : Fin (m+1)→Point n) :
    u.act ((X.modelOf a).base n) v w=(Y.modelOf a).base m := by
  apply FiniteSlot.Full.Entry.ext
  intro i
  apply FiniteSlot.Plot.ext
  intro t
  let x := (X.modelOf a).base n
  have h : Fits X (x.slot i) := x.allowed i
  have e := (developed u.link h).unique (Develop.unit X Y n)
  change (u.execute i h v w).val t=1
  rw [execute_value,e,only_point (bary v t),only_point (v (Fin.last m))]
  change u.g i (AffinePlot.last 0)*(1*1⁻¹)*(u.g i (AffinePlot.last 0))⁻¹=1
  simp

lemma direction (u : Actor a X Y 0) (h : (X.directionTest a d₀).active.fits x)
    (v : Fin (m+1)→Point 0) (w : Fin (m+1)→Point n) :
    (Y.directionTest a (u.link.extend d₀)).active.fits (u.act x v w) := by
  obtain ⟨k,b⟩ := (X.direction_iff a d₀ x).mp h
  apply (Y.direction_iff a _ _).mpr
  have c : Narrow d₀ ∅ x ((X.modelOf a).base n) := k
  have r := u.act_narrow c v w
  rw [Finset.image_empty,act_base] at r
  refine ⟨r,fun i => marked_base.mp ?_⟩
  have z := u.execute_marked i (x.allowed i) (((X.modelOf a).base n).allowed i)
    (marked_base.mpr (b i)) v w
  change Marked Y.room.total ((u.act x v w).slot i) ((u.act ((X.modelOf a).base n) v w).slot i) at z
  rw [act_base] at z
  exact z

end Actor

end HaefligerThurston.Fourier.Vertical

import FourierVerticalPositive
/-!
# The actual bounded-ratio action and both displacement formulas
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

open HaefligerThurston.Paths
open scoped Diagram
variable {J : Type} [DecidableEq ι] [Nonempty ι]
    {p : Bootstrap.Parameters} {Q : Tower.Round.Plan ι p} {τ : Tower.Trace Q J}
    {L : Tower.Levels τ.family} {t l b' : ℕ} {R : Gauge.Rates}
    {P : Paths.Packet τ L t R l b' I}
    {u : ∀ i, (P.run i).Key} {k : I→Paths.Manual.Symbol ι}

variable {g : I→Point r→Lifts ι}

def ratioOf (P : Paths.Packet τ L t R l b' I) (u : ∀ i, (P.run i).Key) : Ratio ι I :=
  fun i => (P.compression i).symm.trans ((P.run i).compress (u i))

def physical (P : Paths.Packet τ L t R l b' I) (u : ∀ i, (P.run i).Key)
    (g : I→Point r→Lifts ι) : Map ι I r := fun i s =>
  (P.compression i).symm.toEquiv.trans ((g i s).val.trans ((P.run i).compress (u i)).toEquiv)

lemma physical_value (P : Paths.Packet τ L t R l b' I) (u : ∀ i, (P.run i).Key)
    (g : I→Point r→Lifts ι) (i : I) (s : Point r) (z : Space ι) :
    physical P u g i s z=(P.run i).compress (u i) (action (g i s) ((P.compression i).symm z)) := rfl

lemma physical_relative (P : Paths.Packet τ L t R l b' I) (u : ∀ i, (P.run i).Key)
    (g : I→Point r→Lifts ι) (i : I) :
    relative (physical P u g) i = Slot.push ((P.run i).compress (u i)) ∘
      (fun s => (motion g i s).val) := by
  funext s
  apply Equiv.ext
  intro z
  change (P.run i).compress (u i) (action (g i s) ((P.compression i).symm ((P.compression i)
    (action (g i (AffinePlot.last r))⁻¹ (((P.run i).compress (u i)).symm z)))))=_
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rfl

omit [DecidableEq ι] [Nonempty ι] in
lemma equal_shift {V : Set (Space ι)} {a : Lifts ι}
    (b : Fourier.commutes V (action a)) {x y : Space ι} (e : x-y∈V) :
    displacement a x=displacement a y := by
  have h := b (x-y) e y
  rw [sub_add_cancel] at h
  change action a x-x=action a y-y
  rw [h];abel

namespace Offer
variable (h : Offer P u k r g)
include h

lemma forward (i : I) (s : Point r) (z : Space ι) :
    physical P u g i s z-ratioOf P u i z =
      (P.run i).compress (u i) (displacement (g i s) z) := by
  obtain ⟨_,_,_,_,_,_,v⟩ := (P.certified i).event_frame (h.used i)
  have a : (P.compression i).symm z-z∈(P.label i).directions := by
    have c := (v.start.motion z).2
    rw [(P.certified i).placed List.mem_cons_self] at c
    exact c
  rw [←equal_shift (h.commutes i s) a,AffinePlot.Sheets.displacement,Pi.sub_apply,map_sub]
  rfl

lemma reverse (i : I) (s : Point r) (z : Space ι) :
    (physical P u g i s).symm z-(ratioOf P u i).symm z =
      P.compression i (displacement (g i s)⁻¹ ((ratioOf P u i).symm z)) := by
  obtain ⟨_,_,_,_,_,_,v⟩ := (P.certified i).event_frame (h.used i)
  have a : ((P.run i).compress (u i)).symm z-(ratioOf P u i).symm z∈(P.label i).directions := by
    rw [←neg_sub]
    apply Submodule.neg_mem
    have c := (v.start.motion (((P.run i).compress (u i)).symm z)).1
    rw [(P.certified i).placed List.mem_cons_self] at c
    exact c
  rw [←equal_shift (Tower.Scope.commute_inv (h.commutes i s)) a,AffinePlot.Sheets.displacement,Pi.sub_apply,map_sub]
  rfl

lemma spatial (i : I) (s : Point r) (z v : Space ι) (b : v∈P.axisSpace i) :
    physical P u g i s (z+v)=physical P u g i s z+ratioOf P u i v := by
  have e : displacement (g i s) (z+v)=displacement (g i s) z :=
    equal_shift (h.commutes i s) (by rw [add_sub_cancel_left];exact (P.certified i).permitted b)
  have c := h.forward i s (z+v)
  rw [e,← h.forward i s z,map_add (ratioOf P u i)] at c
  rw [sub_eq_iff_eq_add.mp c];abel

lemma positive (i : I) (s : Point r) : AffinePlot.Sheets.Positive (physical P u g i s) := by
  obtain ⟨_,_,_,_,_,_,v⟩ := (P.certified i).event_frame (h.used i)
  exact (Spectral.positive v.finish.realized).comp
    ((action_positive _).comp (Spectral.inverse v.start.realized)
      (action_smooth _) (P.compression i).symm.contDiff)
    ((P.run i).compress (u i)).contDiff ((action_smooth _).comp (P.compression i).symm.contDiff)

end Offer

end HaefligerThurston.Fourier.Vertical

import FourierSlotExtension
import SlitObserveModel
/-!
# A single actual array gives finite-slot labels and its based smooth germ
-/
noncomputable section
namespace HaefligerThurston.Fourier.Slot
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ}
    {x y : Point n→Equiv.Perm (Space ι)}

open ThinArray ThinArray.Slit
variable {I : Type} {a : Weight I} {w : Witness a} {s : I→ℝ}
    {F : I→Point n→Equiv.Perm (Space ι)}
    {C : I→Set (Space ι × Space ι)}

lemma extension (h : ∀ i, small (s i) A (F i)) (ha : ∀ n,0≤A n)
    (hs : Assembly.Rates.Rapid w.val s) :
    ThinArray.Extension w (fun i t z => F i t z-z) := by
  unfold small Gauge.Extension at h
  choose u e b v using h
  refine ⟨u,⟨e,fun r => ?_⟩,Eventually.of_forall v⟩
  exact ⟨_,Rapid.rate_scale (ha r) hs,fun i =>
    Gauge.resize (b i r) le_rfl (le_of_eq (mul_comm ..))⟩

def fit (F : I→Point n→Equiv.Perm (Space ι)) (C : I→Set (Space ι × Space ι)) :=
  ∃ ε : ℝ, 0<ε ∧ ∀ᶠ i in cofinite, ∀ t, ∀ p v, (p,v)∈C i →
    ∀ z, dist z p<ε → F i t (z+v)=F i t z+v

lemma fit.seam (u : fit F C) (t : Choice I n) : Paired C (fun i => F i (t i)) := by
  obtain ⟨ε,h,e⟩ := u
  exact ⟨ε,h,e.mono (fun _ g => g _)⟩

structure Array (w : Witness a) (C : I→Set (Space ι × Space ι))
    (F : I→Point n→Equiv.Perm (Space ι)) : Prop where
  finite : ∀ i, FiniteSlot.Valid (F i)
  rapid : ThinArray.Extension w (fun i t z => F i t z-z)
  seam : fit F C

theorem mk [Nonempty ι] (h : ∀ i, small (s i) A (F i)) (ha : ∀ n,0≤A n)
    (hs : Assembly.Rates.Rapid w.val s) (hd : ∀ i,0≤s i)
    (hl : ∀ i, s i*A 1≤1/2) (e : fit F C) : Array w C F :=
  ⟨fun i => (valid (h i) ha (hd i) (hl i)).1,extension h ha hs,e⟩

namespace Array
variable (u : Array w C F)

def plot (i : I) := FiniteSlot.Plot.normalize (F i) (u.finite i)

def read (t : Choice I n) : ambient a (Space ι) := (observe u.rapid t).choose

lemma describes (t : Choice I n) :
    Describes (u.read t) (fun i z => F i (t i) z) := (observe u.rapid t).choose_spec

lemma periodic (t : Choice I n) : u.read t ∈ ThinArray.periodic a C := by
  apply (raw_periodic _).mpr
  apply (u.seam.seam t).congr
  filter_upwards [u.describes t] with i hi
  exact Equiv.ext (fun z => (hi z).symm)

def actual (t : Choice I n) : (seamed a C).val := ⟨u.read t,u.periodic t⟩

lemma smooth : (seamed a C).observations.accepts n u.actual := by
  refine ⟨w,fun i t z => F i t z-z,u.rapid,fun t => (u.describes t).congr ?_⟩
  exact Eventually.of_forall (fun i z => (add_sub_cancel _ _).symm)

def label := Observations.Label.basedAt _ u.actual u.smooth

lemma based (t : Choice I n) :
    Describes (u.label.val t).val (fun i z => (u.plot i).val (t i) z) := by
  have h := u.describes (fun _ => AffinePlot.last n)
  have k : Describes (u.read (fun _ => AffinePlot.last n))⁻¹
      (fun i z => (F i (AffinePlot.last n))⁻¹ z) := by
    filter_upwards [raw_inv (u.read (fun _ => AffinePlot.last n)),h] with i v p
    intro z
    rw [v,Pi.inv_apply,show raw (u.read (fun _ => AffinePlot.last n)) i=F i (AffinePlot.last n) from Equiv.ext p]
  exact (u.describes t).mul k

end Array

end HaefligerThurston.Fourier.Slot

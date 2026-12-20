import FiniteDirect.Order
import FiniteDirect.FramePatch

/-!
# Existence of an anchored system

The inverse frame weighting makes the differential invertible.
All the chosen transitions still represent the given arrows on an
open neighborhood of the original parameter.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Hur Filter Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]
namespace Front
namespace Patch
variable {d : FramedCover n m X} {b : Buffer d} {x : X}
variable {p q : Patch n m} {i j k : IX m} {C : Param n m}

lemma Fits.near (h : p.Fits b x) : ∀ᶠ y in 𝓝 x, p.Fits b y := by
  have ha := (d.isOpen p.anchor).eventually_mem h.anchor_in
  have hc := (d.cv p.anchor).continuousAt ((d.isOpen p.anchor).mem_nhds h.anchor_in)
  have hoo : ∀ᶠ y in 𝓝 x, ∀ i ∈ p.labels, y ∈ d.U i :=
    eventually_all.mpr fun i => eventually_all.mpr fun hi =>
      (d.isOpen i).eventually_mem (h.open_mem i hi)
  have hr : ∀ᶠ y in 𝓝 x, ∀ i ∈ p.labels, Shows d p.anchor i (p.g i) y :=
    eventually_all.mpr fun i => eventually_all.mpr fun hi =>
      shows_local h.anchor_in (h.open_mem i hi) (h.represents i hi)
  have hd : ∀ᶠ y in 𝓝 x, ∀ i, d.v p.anchor y ∈ (p.g i).map.source :=
    eventually_all.mpr fun i => hc.eventually ((p.g i).map.open_source.eventually_mem (h.dom i))
  have hs := ((central_cont d).continuousAt.fst.prodMk hc).eventually
    (p.F.map.open_source.eventually_mem h.source)
  filter_upwards [ha,b.near x,hoo,hr,hd,hs] with y hy ht hv hu he hf
  exact ⟨hy,fun i hi => h.includes i (ht i hi),hv,hu,he,hf⟩

lemma neighborhood (b : Buffer d) (x : X) : ∃ p : Patch n m, ∀ᶠ y in 𝓝 x, p.Fits b y := by
  obtain ⟨i,hi⟩ := b.exists_label x
  have h := b.inside i hi
  have ea (j : IX m) : ∃ g : Chart (Model n), d.v i x ∈ g.map.source ∧
      (x ∈ d.U j → Shows d i j g x) := by
    by_cases hj : x ∈ d.U j
    · obtain ⟨g,hg⟩ := choose_chart h hj
      exact ⟨g,hg.choose,fun _ => hg⟩
    · exact ⟨Chart.unit _,mem_univ _,fun e => (hj e).elim⟩
  choose g hd hr using ea
  have et (j : IX m) (hw : (d.w x).val j ≠ 0) :
      fderiv ℝ (g j).map (d.v i x) * (d.M i x).val = (d.M j x).val := by
    have hj := d.active x j hw
    obtain ⟨_,hj'⟩ := hr j hj
    have e := d.frame i j x h hj
    rw [hj'] at e
    exact congrArg Units.val e
  have ht := tangent_center g _ d x (d.M i x) et
  obtain ⟨F,hF,eF⟩ := blend_chart g _ (central d x).1 hd
    (show IsUnit (tangent g (central d x).1 (d.v i x)) from
      ht.symm ▸ ((d.M i x)⁻¹).isUnit)
  let p : Patch n m := ⟨i,{j | x ∈ d.U j},g,F,eF⟩
  refine ⟨p,Fits.near ?_⟩
  exact ⟨h,fun j hj => b.inside j hj,fun _ hj => hj,hr,hd,hF⟩

lemma Fits.at_label (h : p.Fits b x) (hw : (d.w x).val i ≠ 0) : i ∈ p.labels :=
  h.includes i (b.has x i hw)

lemma Fits.read_label (h : p.Fits b x) (hi : i ∈ p.labels) :
    (p.g i).map (d.v p.anchor x) = d.v i x := by
  obtain ⟨_,e⟩ := h.represents i hi
  exact (congrArg tgt e.symm).trans (d.target _ _ _ h.anchor_in (h.open_mem _ hi))

lemma Fits.central_eq (h : p.Fits b x) :
    p.F.map ((central d x).1,d.v p.anchor x) = central d x := by
  rw [p.law]
  refine Prod.ext rfl ?_
  show ∑ i, (central d x).1 i ((p.g i).map (d.v p.anchor x)) = (central d x).2
  rw [central_snd]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hw : (d.w x).val i = 0
  · rw [coeff_zero d x i hw]; rfl
  · rw [h.read_label (h.at_label hw)]

lemma Fits.back (h : p.Fits b x) :
    p.F.map.symm (central d x) = ((central d x).1,d.v p.anchor x) :=
  (congrArg p.F.map.symm h.central_eq.symm).trans (p.F.map.left_inv h.source)

lemma Fits.root (h : p.Fits b x) : p.root (central d x) = d.v p.anchor x :=
  congrArg Prod.snd h.back

lemma Fits.read (h : p.Fits b x) (hi : i ∈ p.labels) : p.read i (central d x) = d.v i x := by
  rw [Patch.read,h.root,h.read_label hi]

end Patch

end Front
end FiniteOrderTools.FiniteGerms

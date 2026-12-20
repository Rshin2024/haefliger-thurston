import FiniteCritical.HurSigns
import FiniteCritical.HurBoxEquiv
import FiniteCritical.HurStraight
import FiniteCritical.HurCycle

/-! Detecting based simplices by a cocycle on singular chains.
The injectivity direction in the first possible degree,
including degree one for based loop spaces. -/
noncomputable section
namespace FiniteOrderTools.Hur
open scoped Topology unitInterval
variable {k : ℕ} {Y : Type} [TopologicalSpace Y] {y : Y}
variable {n : ℕ} {X : Type} [TopologicalSpace X] {x : X}

open Prism CategoryTheory Limits

lemma compress_of_subsingleton (h : Subsingleton (π_ k Y y)) : Compress y k := by
  intro f hf
  have e : (Quotient.mk' (loop hf) : π_ k Y y) = Quotient.mk' GenLoop.const :=
    h.elim _ _
  exact erase hf (Quotient.exact e)

lemma subsingleton_of_compress (h : Compress y k) : Subsingleton (π_ k Y y) := by
  have null (a : π_ k Y y) : a = Quotient.mk' GenLoop.const := by
    obtain ⟨g,rfl⟩ := Quotient.exists_rep a
    obtain ⟨f,hf,rfl⟩ := present g
    apply Quotient.sound
    have hc : Based y (ContinuousMap.const (S k) y) := fun _ _ => rfl
    exact (Sticks.homotopic_iff hf hc).mpr (h f hf)
  exact ⟨fun a b => (null a).trans (null b).symm⟩

variable {d : D (Loops n x) k}

def recording (hd : Neat d (base n x)) (f : C(S k,Loops n x)) : GroupAt k n x :=
  cls ⟨lastMap d f,hd.based f⟩

lemma recording_based (hd : Neat d (base n x)) {f : C(S k,Loops n x)}
    (hf : Based (base n x) f) : recording hd f = cls ⟨f,hf⟩ := by
  symm
  exact cls_eq.mpr ⟨d f,hd.starts f,fun _ => rfl,hd.keeps _ hf⟩

lemma recording_boundary [NeZero n] [NeZero k] (hd : Neat d (base n x))
    (f : C(S (k+1),Loops n x)) :
    ∑ i : Fin (k+2), (-1 : ℤ)^i.val • recording hd (face i f) = 0 := by
  obtain ⟨g,hg⟩ := compatible_top hd f
  exact zero_boundary (fun i => ⟨_,hd.based (face i f)⟩) g hg

theorem recognition (hn : 0 < n) (hk : 0 < k)
    (low : ∀ i < k, Subsingleton (π_ i (Loops n x) (base n x)))
    (vanish : IsZero ((TopCat.toSSet.obj (TopCat.of (Loops n x))).homology
      (ModuleCat.of ℤ ℤ) k)) : Subsingleton (π_ k (Loops n x) (base n x)) := by
  let _ : NeZero n := ⟨hn.ne'⟩
  let _ : NeZero k := ⟨hk.ne'⟩
  obtain ⟨d,hd⟩ := neat (fun i hi => compress_of_subsingleton (low i hi))
  have hc : recording hd (ContinuousMap.const _ (base n x)) = 0 := by
    rw [recording_based hd (fun _ _ => rfl)]
    exact cls_still
  apply subsingleton_of_compress
  intro f hf
  have hv := test_cocycle hk _ _ hc (recording_boundary hd) vanish hf
  rw [recording_based hd hf,←cls_still (k:=k) (n:=n) (x:=x)] at hv
  exact cls_eq.mp hv

end FiniteOrderTools.Hur
